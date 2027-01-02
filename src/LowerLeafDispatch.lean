import LowerLeafExport

/-! Advance after a lower leaf. The last group has eight leaves
at all three layers. Its last dispatch returns through x1. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (triples)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000


private def advanceCode : Layer → List (BitVec 32)
  | .ht1 => [0xdc7de2e3]
  | _ => [0xdc7dece3]

private def tailCode : Layer → List (BitVec 32)
  | .ht0 => [0x20023a13,0xce0a1ce3,0x00008067]
  | .ht1 => [0x3e023a13,0xce0a10e3,0x00008067]
  | .ht2 => [0x20023a13,0xce0a1ae3,0x00008067]

private theorem advance_at (l : Layer) : CodeAt Signer.image (tailPC l + 84) (advanceCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem tail_at (l : Layer) : CodeAt Signer.image (tailPC l + 88) (tailCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev advance0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x27) (.reg .x7) (.c 0x3efc#64) (.c 0x4128#64)), .branch, 1, 1⟩
theorem advance0 : (symRun {} (advanceCode .ht0) (tailPC .ht0 + 84) 1) = some advance0.res := by rfl
abbrev advance1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x27) (.reg .x7) (.c 0x4a14#64) (.c 0x4c54#64)), .branch, 1, 1⟩
theorem advance1 : (symRun {} (advanceCode .ht1) (tailPC .ht1 + 84) 1) = some advance1.res := by rfl
abbrev advance2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x27) (.reg .x7) (.c 0x5518#64) (.c 0x5744#64)), .branch, 1, 1⟩
theorem advance2 : (symRun {} (advanceCode .ht2) (tailPC .ht2 + 84) 1) = some advance2.res := by rfl
abbrev next0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x4) (.c 0x200#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x3e24#64) (.c 0x4130#64)), .branch, 2, 2⟩
theorem next0 : (symRun {} (tailCode .ht0) (tailPC .ht0 + 88) 2) = some next0.res := by rfl
abbrev next1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x4) (.c 0x3e0#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x4938#64) (.c 0x4c5c#64)), .branch, 2, 2⟩
theorem next1 : (symRun {} (tailCode .ht1) (tailPC .ht1 + 88) 2) = some next1.res := by rfl
abbrev next2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x4) (.c 0x200#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x543c#64) (.c 0x574c#64)), .branch, 2, 2⟩
theorem next2 : (symRun {} (tailCode .ht2) (tailPC .ht2 + 88) 2) = some next2.res := by rfl

def testLeaf : Layer → Result | .ht0 => advance0.res | .ht1 => advance1.res | .ht2 => advance2.res
def testGroup : Layer → Result | .ht0 => next0.res | .ht1 => next1.res | .ht2 => next2.res

variable {l : Layer} {s : MachineState} {g j : Nat}

private theorem leaf_test (pc : s.pc = tailPC l + 84)
    (len : s.getReg .x7 = BitVec.ofNat 64 (size l g))
    (next : s.getReg .x27 = BitVec.ofNat 64 (j+1)) (hj : j < size l g) :
    Steps Signer.image s 1 1 (s.setPC (if j+1 < size l g then leafPC l else tailPC l + 88)) := by
  have trace : Steps Signer.image s 1 1 ((testLeaf l).toState s) := by
    cases l
    · exact symRun_sound advance2 (advance_at .ht2) s pc trivial
    · exact symRun_sound advance1 (advance_at .ht1) s pc trivial
    · exact symRun_sound advance0 (advance_at .ht0) s pc trivial
  have same : (testLeaf l).toState s =
      s.setPC (if (s.getReg .x27).ult (s.getReg .x7) then leafPC l else tailPC l + 88) := by
    have eq : (testLeaf l).pc.eval s =
        if (s.getReg .x27).ult (s.getReg .x7) then leafPC l else tailPC l + 88 := by
      cases l <;> rfl
    unfold Result.toState
    rw [eq]
    apply MachineState.ext' <;> try rfl
    funext r
    cases l <;> cases r <;> rfl
    cases l <;> rfl
  have small : size l g ≤ 12 := Nat.min_le_left _ _
  rw [same, next, len] at trace
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show size l g < 2^64 by omega)] at trace
  exact trace

private theorem group_test (pc : s.pc = tailPC l + 88)
    (next : s.getReg .x4 = BitVec.ofNat 64 (12*g+j+1))
    (hj : j < size l g) (last : ¬ j+1 < size l g) :
    ∃ t, Steps Signer.image s (if g+1 < groups l then 2 else 3)
        (if g+1 < groups l then 2 else 3) t ∧
      t.pc = (if g+1 < groups l then base l + 28 else s.getReg .x1 &&& ~~~1#64) ∧
      RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let u := (testGroup l).toState s
  have trace : Steps Signer.image s 2 2 u := by
    cases l
    · exact symRun_sound next2 (tail_at .ht2) s pc trivial
    · exact symRun_sound next1 (tail_at .ht1) s pc trivial
    · exact symRun_sound next0 (tail_at .ht0) s pc trivial
  have regs : RegsPreserved [.x20] s u :=
    SymState.regsPreserved (st := (testGroup l).st) (by cases l <;> decide) s _
  have mem : ∀ a, u.getMem a = s.getMem a := by cases l <;> exact fun _ => rfl
  have branch : u.pc =
      if ((if (s.getReg .x4).ult (BitVec.ofNat 64 (count l)) then 1#64 else 0#64) != 0)
      then base l + 28 else tailPC l + 88 + 8 := by cases l <;> rfl
  have bound : count l ≤ 992 := by cases l <;> decide
  have more : 12*g+j+1 < count l ↔ g+1 < groups l := by
    cases l <;> simp only [size,count,groups] at hj last ⊢ <;> omega
  unfold size at hj
  rw [next] at branch
  simp only [BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 12*g+j+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show count l < 2^64 by omega),more] at branch
  by_cases h : g+1 < groups l
  · rw [if_pos h,if_pos h]
    exact ⟨u,trace,by simpa [h] using branch,regs,mem⟩
  · rw [if_neg h,if_neg h]
    have ret : u.pc = tailPC l + 88 + BitVec.ofNat 64 (4*2) := by
      simp only [if_neg h] at branch
      exact branch
    have done := Steps.of_ret (tail_at l) 2 (by cases l <;> rfl) u ret
    refine ⟨_,trace.trans done,?_,?_,mem⟩
    · change u.getReg .x1 &&& ~~~1#64 = _
      rw [regs _ (by decide)]
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact regs r hr

def exitCost (l : Layer) (g j : Nat) :=
  if j+1 < size l g then 22 else if g+1 < groups l then 24 else 25

def nextPC (l : Layer) (g j : Nat) (ret : Word) :=
  if j+1 < size l g then leafPC l else if g+1 < groups l then base l + 28 else ret &&& ~~~1#64

structure Dispatched (l : Layer) (s t : MachineState) (g j : Nat) : Prop where
  pc : t.pc = nextPC l g j (s.getReg .x1)
  dst : t.getReg .x3 = triples (12*g+j+1)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+j+1)
  withinGroup : t.getReg .x27 = BitVec.ofNat 64 (j+1)
  regs : RegsPreserved [.x3,.x4,.x20,.x27] s t
  output : Exported l s t (12*g+j)

/-- Copy the last three endpoints. The branch uses the group length
first and checks the overall bound for the layer only on a group boundary. -/
theorem dispatch (pc : s.pc = tailPC l) (ends : s.getReg .x28 = 0x6000)
    (hj : j < size l g) (dst : s.getReg .x3 = triples (12*g+j))
    (leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g+j))
    (len : s.getReg .x7 = BitVec.ofNat 64 (size l g))
    (offset : s.getReg .x27 = BitVec.ofNat 64 j) :
    ∃ t, Steps Signer.image s (exitCost l g j) (exitCost l g j) t ∧ Dispatched l s t g j := by
  have hf : 12*g+j < 992 := by cases l <;> simp only [size,count] at hj <;> omega
  obtain ⟨u, run, pu, next, lf, ix, regs, output⟩ := export_run pc ends hf dst
  rw [leaf, ← show BitVec.ofNat 64 1 = (1 : Word) from rfl, ← BitVec.ofNat_add] at lf
  rw [offset, ← show BitVec.ofNat 64 1 = (1 : Word) from rfl, ← BitVec.ofNat_add] at ix
  have step := leaf_test pu ((regs .x7 (by decide)).trans len) ix hj
  unfold exitCost
  by_cases h : j+1 < size l g
  · rw [if_pos h] at step ⊢
    refine ⟨_, run.trans step, if_pos h |>.symm, next, lf, ix, ?_, ⟨output.words, output.frame⟩⟩
    intro r hr
    rw [MachineState.getReg_setPC]
    exact regs r hr
  · rw [if_neg h] at step ⊢
    let v := u.setPC (tailPC l + 88)
    obtain ⟨t, finish, pt, rt, mt⟩ := group_test (l := l) (s := v) rfl lf hj h
    have cost : (if g+1 < groups l then 24 else 25) = 21+1+(if g+1 < groups l then 2 else 3) := by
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

/-- Total ordinary steps (also cycles) in the copy, dispatch and
return segments over one complete lower tree. -/
theorem dispatch_total (l : Layer) :
    (List.ofFn fun g : Fin (groups l) =>
      (List.ofFn fun j : Fin (size l g.val) => exitCost l g.val j.val).sum).sum =
      22 * count l + 2 * groups l + 1 := by
  cases l <;> decide +kernel

#print axioms dispatch_total
#print axioms dispatch
end Alias29.U2752.LowerLeaf
