import LeafFoldCode
import LeafMarkEnd
import LeafFoldSchedule

namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

section
def changed : List Reg := [.x15,.x20,.x21,.x22]

def loadSteps (j : Nat) := if j = 12 then 14 else 20

def firstHigh (s : MachineState) (j : Nat) :=
  s.getReg .x15 ||| (s.getMem (endpointAddr j + 16) <<< (1 : Nat))

def combined (s : MachineState) (j : Nat) :=
  if j = 12 then firstHigh s j
  else firstHigh s j ||| (s.getMem (endpointAddr j + 40) <<< (2 : Nat))

structure Loaded (s t : MachineState) (j : Nat) : Prop where
  mask : t.getReg .x15 = combined s j
  left0 : t.getMem 0x2020 = s.getMem (endpointAddr j)
  left1 : t.getMem 0x2028 = s.getMem (endpointAddr j + 8)
  right0 : t.getMem 0x2030 = if j = 12 then 0 else s.getMem (endpointAddr j + 24)
  right1 : t.getMem 0x2038 = if j = 12 then 0 else s.getMem (endpointAddr j + 32)
  regs : RegsPreserved changed s t
  frame : ∀ a : Word, a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat → t.getMem a = s.getMem a

variable {m : Mode} {s : MachineState} {j : Nat}

private theorem left_ok (dst : s.getReg .x10 = 0x2000) (hj : j < 22)
    (addr : 24#64 * s.getReg .x21 + s.getReg .x28 = endpointAddr j) :
    loadLeft.res.obligs s := by
  simp only [Result.obligs, loadLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
    dst, addr, BitVec.add_zero]
  repeat' apply And.intro
  all_goals first | decide | apply accessValid_of_nat | apply ne_of_apply_ne BitVec.toNat
  all_goals simp [BitVec.toNat_add, endpoint_nat hj, MEMORY_BYTES]
  all_goals try rw [Nat.mod_eq_of_lt (by omega)]
  all_goals omega

private theorem right_ok (dst : s.getReg .x10 = 0x2000) (hj : j < 22)
    (addr : s.getReg .x22 = endpointAddr j) : loadRight.res.obligs s := by
  simp only [Result.obligs, loadRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, dst, addr]
  repeat' apply And.intro
  all_goals first | decide | apply accessValid_of_nat | apply ne_of_apply_ne BitVec.toNat
  all_goals simp [BitVec.toNat_add, endpoint_nat hj, MEMORY_BYTES]
  all_goals try rw [Nat.mod_eq_of_lt (by omega)]
  all_goals omega

private theorem left_run (pc : s.pc = site m 144) (dst : s.getReg .x10 = 0x2000)
    (base : s.getReg .x28 = 0x6000) (idx : s.getReg .x21 = BitVec.ofNat 64 j) (hj : j < 22) :
    ∃ t, Steps m.image s 12 15 t ∧
      t.pc = (if j = 12 then site m 224 else site m 192) ∧
      t.getReg .x22 = endpointAddr j ∧ t.getReg .x15 = firstHigh s j ∧
      RegsPreserved changed s t ∧ t.getMem 0x2020 = s.getMem (endpointAddr j) ∧
      t.getMem 0x2028 = s.getMem (endpointAddr j + 8) ∧
      ∀ a, a ≠ 0x2020 → a ≠ 0x2028 → t.getMem a = s.getMem a := by
  let t := loadLeft.res.st.toState s (loadLeft.res.pc.eval s + (site m 144 - 0x1000#64))
  let dest := 24#64 * s.getReg .x21 + s.getReg .x28
  have addr : dest = endpointAddr j := by
    unfold dest
    rw [idx, base, BitVec.add_comm, endpointAddr, BitVec.ofNat_add, BitVec.ofNat_mul]
    rfl
  have run : Steps m.image s 12 15 t :=
    symRun_reloc loadLeft (by decide) (left_at m) s pc (left_ok dst hj addr)
  have mem (a : Word) : t.getMem a =
      if a = s.getReg .x10 + 40 then s.getMem (dest + 8) else
      if a = s.getReg .x10 + 32 then s.getMem dest else s.getMem a := rfl
  simp only [dst, addr, show (0x2000 : Word) + 40 = 0x2028 from rfl,
    show (0x2000 : Word) + 32 = 0x2020 from rfl] at mem
  refine ⟨t, run, ?_, addr, ?_, SymState.regsPreserved (st := loadLeft.res.st) (by decide) s _,
    ?_, ?_, ?_⟩
  · change (if s.getReg .x21 + (-12#64) == 0 then 4176#64 else 4144#64) +
      (site m 144 - 0x1000#64) = _
    have cmp : s.getReg .x21 + (-12#64) = 0 ↔ j = 12 := by
      rw [idx]
      constructor
      · intro eq
        have z : BitVec.ofNat 64 j = 12#64 :=
          add_right_cancel (show BitVec.ofNat 64 j + (-12#64) = 12#64 + (-12#64) from eq)
        have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
        exact small.symm.trans (congrArg BitVec.toNat z)
      · rintro rfl; rfl
    simp only [beq_iff_eq, cmp]
    split <;> cases m <;> rfl
  · change s.getReg .x15 ||| (s.getMem (dest+16) <<< (1 : Nat)) = _
    rw [addr]
    rfl
  · rw [mem, if_neg (by decide), if_pos rfl]
  · rw [mem, if_pos rfl]
  · intro a n0 n1
    rw [mem, if_neg n1, if_neg n0]

private theorem right_run (pc : s.pc = site m 192) (dst : s.getReg .x10 = 0x2000)
    (addr : s.getReg .x22 = endpointAddr j) (hj : j < 22) :
    ∃ t, Steps m.image s 8 8 t ∧ t.pc = m.header ∧
      t.getReg .x15 = s.getReg .x15 ||| (s.getMem (endpointAddr j + 40) <<< (2 : Nat)) ∧
      RegsPreserved changed s t ∧ t.getMem 0x2030 = s.getMem (endpointAddr j + 24) ∧
      t.getMem 0x2038 = s.getMem (endpointAddr j + 32) ∧
      ∀ a, a ≠ 0x2030 → a ≠ 0x2038 → t.getMem a = s.getMem a := by
  let t := loadRight.res.st.toState s (loadRight.res.pc.eval s + (site m 192 - 0x1000#64))
  have mem (a : Word) : t.getMem a =
      if a = s.getReg .x10 + 56 then s.getMem (s.getReg .x22 + 32) else
      if a = s.getReg .x10 + 48 then s.getMem (s.getReg .x22 + 24) else s.getMem a := rfl
  simp only [dst, addr, show (0x2000 : Word) + 56 = 0x2038 from rfl,
    show (0x2000 : Word) + 48 = 0x2030 from rfl] at mem
  refine ⟨t, symRun_reloc loadRight (by decide) (right_at m) s pc (right_ok dst hj addr),
    by cases m <;> rfl, ?_, SymState.regsPreserved (st := loadRight.res.st) (by decide) s _,
    ?_, ?_, ?_⟩
  · rw [← addr]; rfl
  · rw [mem, if_neg (by decide), if_pos rfl]
  · rw [mem, if_pos rfl]
  · intro a n0 n1
    rw [mem, if_neg n1, if_neg n0]

private theorem pad_run (pc : s.pc = site m 224) (dst : s.getReg .x10 = 0x2000) :
    ∃ t, Steps m.image s 2 2 t ∧ t.pc = m.header ∧
      t.getReg .x15 = s.getReg .x15 ∧ RegsPreserved changed s t ∧
      t.getMem 0x2030 = 0 ∧ t.getMem 0x2038 = 0 ∧
      ∀ a, a ≠ 0x2030 → a ≠ 0x2038 → t.getMem a = s.getMem a := by
  have ok : pad.res.obligs s := by
    simp only [Result.obligs, pad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, dst]
    decide
  let t := pad.res.st.toState s (pad.res.pc.eval s + (site m 224 - 0x1000#64))
  have mem (a : Word) : t.getMem a =
      if a = s.getReg .x10 + 56 then 0 else if a = s.getReg .x10 + 48 then 0 else s.getMem a := rfl
  simp only [dst, show (0x2000 : Word) + 56 = 0x2038 from rfl,
    show (0x2000 : Word) + 48 = 0x2030 from rfl] at mem
  refine ⟨t, symRun_reloc pad (by decide) (pad_at m) s pc ok,
    by cases m <;> rfl, rfl, SymState.regsPreserved (st := pad.res.st) (by decide) s _,
    ?_, ?_, ?_⟩
  · rw [mem, if_neg (by decide), if_pos rfl]
  · rw [mem, if_pos rfl]
  · intro a n0 n1
    rw [mem, if_neg n1, if_neg n0]

theorem load_pair (pc : s.pc = site m 144) (dst : s.getReg .x10 = 0x2000)
    (base : s.getReg .x28 = 0x6000) (idx : s.getReg .x21 = BitVec.ofNat 64 j) (hj : j < 22) :
    ∃ t, Steps m.image s (loadSteps j) (loadSteps j + 3) t ∧ t.pc = m.header ∧ Loaded s t j := by
  obtain ⟨u, su, pu, p, hi, ru, lo, mid, mu⟩ := left_run pc dst base idx hj
  have packet := (ru .x10 (by decide)).trans dst
  by_cases padded : j = 12
  · rw [if_pos padded] at pu
    obtain ⟨t, ut, pt, top, rt, r0, r1, mt⟩ := pad_run pu packet
    rw [loadSteps, if_pos padded]
    refine ⟨_, su.trans ut, pt, ?_, ?_, ?_, r0.trans (if_pos padded).symm,
      r1.trans (if_pos padded).symm, fun r hr => (rt r hr).trans (ru r hr), ?_⟩
    · rw [top, hi, combined, if_pos padded]
    · rw [mt _ (by decide) (by decide), lo]
    · rw [mt _ (by decide) (by decide), mid]
    · intro a ha
      rw [mt, mu] <;> rintro rfl <;> revert ha <;> decide
  · rw [if_neg padded] at pu
    obtain ⟨t, ut, pt, top, rt, r0, r1, mt⟩ := right_run pu packet p hj
    have preserved (offset : Nat) (ho : offset ≤ 40) :
        u.getMem (endpointAddr j + BitVec.ofNat 64 offset) =
        s.getMem (endpointAddr j + BitVec.ofNat 64 offset) := by
      apply mu <;> apply ne_of_apply_ne BitVec.toNat <;>
        simp [BitVec.toNat_add, endpoint_nat hj, BitVec.toNat_ofNat] <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    rw [loadSteps, if_neg padded]
    refine ⟨_, su.trans ut, pt, ?_, ?_, ?_, ?_, ?_,
      fun r hr => (rt r hr).trans (ru r hr), ?_⟩
    · rw [top, hi, combined, if_neg padded]
      exact congrArg (fun w : Word => firstHigh s j ||| (w <<< (2 : Nat))) (preserved 40 le_rfl)
    · rw [mt _ (by decide) (by decide), lo]
    · rw [mt _ (by decide) (by decide), mid]
    · rw [r0, if_neg padded]
      exact preserved 24 (by decide)
    · rw [r1, if_neg padded]
      exact preserved 32 (by decide)
    · intro a ha
      rw [mt, mu] <;> rintro rfl <;> revert ha <;> decide
end

def steps (i : Fin 9) (k : Nat) := (choice i k).steps + loadSteps (firstIndex i k)
def cycles (i : Fin 9) (k : Nat) := (choice i k).cycles + (loadSteps (firstIndex i k) + 3)

theorem cost (i : Fin 9) {k : Nat} (hk : k < 42) :
    steps i k ≤ 45 ∧ cycles i k ≤ 51 := by
  obtain ⟨_, hs, hc⟩ := selected i hk
  unfold steps cycles loadSteps
  split <;> omega

theorem select_pair {s : MachineState} {m : Mode} (i : Fin 9) {k : Nat} (hk : k < 42)
    (pc : s.pc = m.test + 12) (digit : s.getReg .x9 = BitVec.ofNat 64 (13+i.val))
    (step : s.getReg .x29 = BitVec.ofNat 64 k) (dst : s.getReg .x10 = 0x2000)
    (base : s.getReg .x28 = 0x6000) :
    ∃ t, Steps m.image s (steps i k) (cycles i k) t ∧ t.pc = m.header ∧
      Loaded s t (firstIndex i k) := by
  have control := route (m := m) (s := s) pc
  rw [digit, step] at control
  change Routed m s (choice i k) at control
  obtain ⟨u, su, pu, pick, ru, mu⟩ := control
  rw [(selected i hk).1] at pick
  have small : firstIndex i k < 22 := by have h := (earlier i k).1; omega
  obtain ⟨t, ut, pt, pair⟩ := load_pair pu ((ru _ (by decide)).trans dst)
    ((ru _ (by decide)).trans base) pick small
  refine ⟨_, su.trans ut, pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pair.mask, combined, firstHigh, mu, ru .x15 (by decide)]
  · rw [pair.left0, mu]
  · rw [pair.left1, mu]
  · rw [pair.right0, mu]
  · rw [pair.right1, mu]
  · intro r hr
    exact (pair.regs r hr).trans (ru r (by simp [changed] at hr; simp [temp, hr]))
  · exact fun a ha => (pair.frame a ha).trans (mu a)

end Alias29.U2752.LeafMark.Fold
