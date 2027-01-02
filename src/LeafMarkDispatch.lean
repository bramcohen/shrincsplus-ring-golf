import LeafMarkExit
import LeafMarkEnd
import LeafMarkStore

/-! Control at the HT3 leaf boundary, including the four-leaf last group. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

def size (g : Nat) := min 12 (412 - 12*g)

theorem full_size {g : Nat} (h : g < 34) : size g = 12 := by unfold size; omega
theorem short_size : size 34 = 4 := by decide

def moreLeaf (m : Mode) : List (BitVec 32) :=
  [if m = .sign then 0xda7de4e3 else 0xdc7deee3]
def moreGroup (m : Mode) : List (BitVec 32) :=
  [0x19c23a13, if m = .sign then 0xcc0a12e3 else 0xce0a1ce3]

private theorem leaf_at (m : Mode) : CodeAt m.image (m.tailPC + 84) (moreLeaf m) := by
  cases m with
  | keygen => exact CodeAt.sub (tail_at .keygen) 49 1 (by decide)
  | sign => exact CodeAt.sub (tail_at .sign) 49 1 (by decide)

private theorem group_at (m : Mode) : CodeAt m.image (m.tailPC + 88) (moreGroup m) := by
  cases m with
  | keygen => exact CodeAt.sub (tail_at .keygen) 50 2 (by decide)
  | sign => exact CodeAt.sub (tail_at .sign) 50 2 (by decide)

abbrev leafK.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x27) (.reg .x7) (.c 0x183c#64) (.c 0x1a64#64)), .branch, 1, 1⟩
theorem leafK : (symRun {} (moreLeaf .keygen) 6752 1) = some leafK.res := by rfl
abbrev leafS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x27) (.reg .x7) (.c 0x5efc#64) (.c 0x6158#64)), .branch, 1, 1⟩
theorem leafS : (symRun {} (moreLeaf .sign) 24916 1) = some leafS.res := by rfl
abbrev groupK.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x4) (.c 0x19c#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x1760#64) (.c 0x1a6c#64)), .branch, 2, 2⟩
theorem groupK : (symRun {} (moreGroup .keygen) 6756 2) = some groupK.res := by rfl
abbrev groupS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x4) (.c 0x19c#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x5e20#64) (.c 0x6160#64)), .branch, 2, 2⟩
theorem groupS : (symRun {} (moreGroup .sign) 24920 2) = some groupS.res := by rfl

def testLeaf : Mode → Result | .keygen => leafK.res | .sign => leafS.res
def testGroup : Mode → Result | .keygen => groupK.res | .sign => groupS.res

variable {m : Mode} {s : MachineState} {g j : Nat}

private theorem leaf_test (pc : s.pc = m.tailPC + 84)
    (count : s.getReg .x7 = BitVec.ofNat 64 (size g))
    (next : s.getReg .x27 = BitVec.ofNat 64 (j+1)) (hj : j < size g) :
    Steps m.image s 1 1 (s.setPC (if j+1 < size g then m.leaf else m.tailPC + 88)) := by
  have trace : Steps m.image s 1 1 ((testLeaf m).toState s) := by
    cases m with
    | keygen => exact symRun_sound leafK (leaf_at .keygen) s pc (by trivial)
    | sign => exact symRun_sound leafS (leaf_at .sign) s pc (by trivial)
  have same : (testLeaf m).toState s =
      s.setPC (if (s.getReg .x27).ult (s.getReg .x7) then m.leaf else m.tailPC + 88) := by
    have eq : (testLeaf m).pc.eval s =
        if (s.getReg .x27).ult (s.getReg .x7) then m.leaf else m.tailPC + 88 := by
      cases m <;> rfl
    unfold Result.toState
    rw [eq]
    apply MachineState.ext' <;> try rfl
    funext r
    cases m <;> cases r <;> rfl
    cases m <;> rfl
  have small : size g ≤ 12 := Nat.min_le_left _ _
  rw [same, next, count] at trace
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show size g < 2^64 by omega)] at trace
  exact trace

private theorem group_test (pc : s.pc = m.tailPC + 88)
    (next : s.getReg .x4 = BitVec.ofNat 64 (12*g+j+1))
    (hj : j < size g) (last : ¬ j+1 < size g) :
    ∃ t, Steps m.image s (if g < 34 then 2 else 3) (if g < 34 then 2 else 3) t ∧
      t.pc = (if g < 34 then m.group else s.getReg .x1 &&& ~~~1#64) ∧
      RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let u := (testGroup m).toState s
  have trace : Steps m.image s 2 2 u := by
    cases m with
    | keygen => exact symRun_sound groupK (group_at .keygen) s pc (by trivial)
    | sign => exact symRun_sound groupS (group_at .sign) s pc (by trivial)
  have regs : RegsPreserved [.x20] s u :=
    SymState.regsPreserved (st := (testGroup m).st) (by cases m <;> decide) s _
  have mem : ∀ a, u.getMem a = s.getMem a := by cases m <;> exact fun _ => rfl
  have branch : u.pc =
      if ((if (s.getReg .x4).ult 412 then 1#64 else 0#64) != 0)
      then m.group else m.header + 208 := by cases m <;> rfl
  unfold size at hj last
  rw [next] at branch
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 12*g+j+1 < 2^64 by omega),
    show (412 : Word).toNat = 412 from rfl] at branch
  by_cases h : g < 34
  · rw [if_pos h, if_pos h]
    exact ⟨u, trace, by simpa [show 12*g+j+1 < 412 by omega] using branch, regs, mem⟩
  · rw [if_neg h, if_neg h]
    have ret : u.pc = m.header + BitVec.ofNat 64 (4*52) := by
      simp only [if_neg (show ¬ 12*g+j+1 < 412 by omega)] at branch
      exact branch
    have done := Steps.of_ret (tail_at m) 52 (by cases m <;> rfl) u ret
    refine ⟨_, trace.trans done, ?_, ?_, mem⟩
    · change u.getReg .x1 &&& ~~~1#64 = _
      rw [regs _ (by decide)]
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact regs r hr

def exitCost (g j : Nat) := if j+1 < size g then 22 else if g < 34 then 24 else 25

def nextPC (m : Mode) (g j : Nat) (ret : Word) :=
  if j+1 < size g then m.leaf else if g < 34 then m.group else ret &&& ~~~1#64

structure Dispatched (m : Mode) (s t : MachineState) (g j : Nat) : Prop where
  pc : t.pc = nextPC m g j (s.getReg .x1)
  dst : t.getReg .x3 = triples (12*g+j+1)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+j+1)
  withinGroup : t.getReg .x27 = BitVec.ofNat 64 (j+1)
  regs : RegsPreserved [.x3,.x4,.x20,.x27] s t
  output : Exported s t (12*g+j)

/-- Copy the last three endpoints. The branch uses the group length
first and checks the overall bound of 412 only on a group boundary. -/
theorem dispatch (pc : s.pc = m.tailPC) (ends : s.getReg .x28 = 0x6000)
    (hj : j < size g) (dst : s.getReg .x3 = triples (12*g+j))
    (leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g+j))
    (count : s.getReg .x7 = BitVec.ofNat 64 (size g))
    (offset : s.getReg .x27 = BitVec.ofNat 64 j) :
    ∃ t, Steps m.image s (exitCost g j) (exitCost g j) t ∧ Dispatched m s t g j := by
  have hf : 12*g+j < 412 := by unfold size at hj; omega
  obtain ⟨u, run, pu, next, lf, ix, regs, output⟩ := export_run pc ends hf dst
  rw [leaf, ← show BitVec.ofNat 64 1 = (1 : Word) from rfl, ← BitVec.ofNat_add] at lf
  rw [offset, ← show BitVec.ofNat 64 1 = (1 : Word) from rfl, ← BitVec.ofNat_add] at ix
  have step := leaf_test pu ((regs .x7 (by decide)).trans count) ix hj
  unfold exitCost
  by_cases h : j+1 < size g
  · rw [if_pos h] at step ⊢
    refine ⟨_, run.trans step, if_pos h |>.symm, next, lf, ix, ?_, ⟨output.words, output.frame⟩⟩
    intro r hr
    rw [MachineState.getReg_setPC]
    exact regs r hr
  · rw [if_neg h] at step ⊢
    let v := u.setPC (m.tailPC + 88)
    obtain ⟨t, finish, pt, rt, mt⟩ := group_test (m := m) (s := v) rfl lf hj h
    have cost : (if g < 34 then 24 else 25) = 21+1+(if g < 34 then 2 else 3) := by
      split <;> rfl
    have carry (r : Reg) (hr : r ∉ [.x20]) : t.getReg r = u.getReg r :=
      (rt r hr).trans MachineState.getReg_setPC
    rw [cost]
    refine ⟨_, (run.trans step).trans finish, ?_, (carry _ (by decide)).trans next,
      (carry _ (by decide)).trans lf, (carry _ (by decide)).trans ix, ?_, ⟨?_,?_⟩⟩
    · have ra : v.getReg .x1 = s.getReg .x1 := regs .x1 (by decide)
      rw [pt, nextPC, if_neg h, ra]
    · intro r hr
      exact (carry r (by simp at hr ⊢; exact hr.2.2.1)).trans
        (regs r hr)
    · exact fun a ha => (mt _).trans (output.words a ha)
    · exact fun a ha => (mt _).trans (output.frame a ha)

#print axioms dispatch
end Alias29.U2752.LeafMark
