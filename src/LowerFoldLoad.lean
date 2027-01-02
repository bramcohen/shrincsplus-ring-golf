import LowerFoldSchedule
import LeafMarkEnd

/-! Load the two 24-byte endpoints chosen by the selector. The low and
middle limbs become the last four packet words. The high limbs join
the live node's high bit in x15. Only HT1 has a padding case. -/
namespace Alias29.U2752.LowerFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open LeafMark (endpointAddr endpoint_nat)
open LeafMark.Fold (loadLeft loadRight pad)

def changed : List Reg := [.x15,.x20,.x21,.x22]

def firstHigh (s : MachineState) (j : Nat) :=
  s.getReg .x15 ||| (s.getMem (endpointAddr j + 16) <<< (1 : Nat))

def combined (m : Layer) (s : MachineState) (j : Nat) :=
  if padded m j then firstHigh s j
  else firstHigh s j ||| (s.getMem (endpointAddr j + 40) <<< (2 : Nat))

structure Loaded (m : Layer) (s t : MachineState) (j : Nat) : Prop where
  mask : t.getReg .x15 = combined m s j
  left0 : t.getMem 0x2020 = s.getMem (endpointAddr j)
  left1 : t.getMem 0x2028 = s.getMem (endpointAddr j + 8)
  right0 : t.getMem 0x2030 = if padded m j then 0 else s.getMem (endpointAddr j + 24)
  right1 : t.getMem 0x2038 = if padded m j then 0 else s.getMem (endpointAddr j + 32)
  regs : RegsPreserved changed s t
  frame : ∀ a : Word, a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat → t.getMem a = s.getMem a

variable {m : Layer} {s : MachineState} {j : Nat}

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

private theorem left_run (pc : s.pc = site m 33) (dst : s.getReg .x10 = 0x2000)
    (base : s.getReg .x28 = 0x6000) (idx : s.getReg .x21 = w j) (hj : j < 22) :
    ∃ t, Steps image s (leftLen m) (leftLen m + 3) t ∧
      t.pc = (if padded m j then site .ht1 53 else site m (33+leftLen m)) ∧
      t.getReg .x22 = endpointAddr j ∧ t.getReg .x15 = firstHigh s j ∧
      RegsPreserved changed s t ∧ t.getMem 0x2020 = s.getMem (endpointAddr j) ∧
      t.getMem 0x2028 = s.getMem (endpointAddr j + 8) ∧
      ∀ a, a ≠ 0x2020 → a ≠ 0x2028 → t.getMem a = s.getMem a := by
  let op := variant m evenLeft.res loadLeft.res
  let t := op.st.toState s (op.pc.eval s + (site m 33 - 0x1000#64))
  let dest := 24#64 * s.getReg .x21 + s.getReg .x28
  have addr : dest = endpointAddr j := by
    unfold dest
    rw [idx,base,BitVec.add_comm,endpointAddr,BitVec.ofNat_add,BitVec.ofNat_mul]
    rfl
  have run : Steps image s (leftLen m) (leftLen m+3) t := by
    cases m
    case ht1 =>
      exact symRun_reloc loadLeft (by decide) (left_at .ht1) s pc (left_ok dst hj addr)
    all_goals exact symRun_reloc evenLeft (by decide) (left_at _) s pc (left_ok dst hj addr)
  have mem (a : Word) : t.getMem a =
      if a = s.getReg .x10 + 40 then s.getMem (dest + 8) else
      if a = s.getReg .x10 + 32 then s.getMem dest else s.getMem a := by cases m <;> rfl
  simp only [dst,addr,show (0x2000 : Word) + 40 = 0x2028 from rfl,
    show (0x2000 : Word) + 32 = 0x2020 from rfl] at mem
  refine ⟨t,run,?_,by cases m <;> exact addr,?_,
    SymState.regsPreserved (st := op.st) (by cases m <;> rfl) s _,?_,?_,?_⟩
  · cases m
    case ht2 => rfl
    case ht0 => rfl
    change (if s.getReg .x21 + (-12#64) == 0 then 4176#64 else 4144#64) +
      (site .ht1 33 - 0x1000#64) = _
    have cmp : s.getReg .x21 + (-12#64) = 0 ↔ j = 12 := by
      rw [idx]
      constructor
      · intro eq
        have z : w j = 12#64 :=
          add_right_cancel (show w j + (-12#64) = 12#64 + (-12#64) from eq)
        have small : (w j).toNat = j := Nat.mod_eq_of_lt (by omega)
        exact small.symm.trans (congrArg BitVec.toNat z)
      · rintro rfl; rfl
    simp only [padded,variant,beq_iff_eq,cmp,decide_eq_true_eq]
    split <;> rfl
  · unfold firstHigh
    rw [← addr]
    cases m <;> rfl
  · rw [mem,if_neg (by decide),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro a n0 n1
    rw [mem,if_neg n1,if_neg n0]

private theorem right_run (pc : s.pc = site m (33+leftLen m)) (dst : s.getReg .x10 = 0x2000)
    (addr : s.getReg .x22 = endpointAddr j) (hj : j < 22) :
    ∃ t, Steps image s (rightLen m) (rightLen m) t ∧ t.pc = finish m ∧
      t.getReg .x15 = s.getReg .x15 ||| (s.getMem (endpointAddr j + 40) <<< (2 : Nat)) ∧
      RegsPreserved changed s t ∧ t.getMem 0x2030 = s.getMem (endpointAddr j + 24) ∧
      t.getMem 0x2038 = s.getMem (endpointAddr j + 32) ∧
      ∀ a, a ≠ 0x2030 → a ≠ 0x2038 → t.getMem a = s.getMem a := by
  let op := variant m evenRight.res loadRight.res
  let t := op.st.toState s (op.pc.eval s + (site m (33+leftLen m) - 0x1000#64))
  have mem (a : Word) : t.getMem a =
      if a = s.getReg .x10 + 56 then s.getMem (s.getReg .x22 + 32) else
      if a = s.getReg .x10 + 48 then s.getMem (s.getReg .x22 + 24) else s.getMem a := by
    cases m <;> rfl
  simp only [dst,addr,show (0x2000 : Word) + 56 = 0x2038 from rfl,
    show (0x2000 : Word) + 48 = 0x2030 from rfl] at mem
  have run : Steps image s (rightLen m) (rightLen m) t := by
    cases m
    case ht1 =>
      exact symRun_reloc loadRight (by decide) (right_at .ht1) s pc (right_ok dst hj addr)
    all_goals exact symRun_reloc evenRight (by decide) (right_at _) s pc (right_ok dst hj addr)
  refine ⟨t,run,by cases m <;> rfl,?_,
    SymState.regsPreserved (st := op.st) (by cases m <;> rfl) s _,?_,?_,?_⟩
  · rw [← addr]; cases m <;> rfl
  · rw [mem,if_neg (by decide),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro a n0 n1
    rw [mem,if_neg n1,if_neg n0]

private theorem pad_run (pc : s.pc = site .ht1 53) (dst : s.getReg .x10 = 0x2000) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = finish .ht1 ∧
      t.getReg .x15 = s.getReg .x15 ∧ RegsPreserved changed s t ∧
      t.getMem 0x2030 = 0 ∧ t.getMem 0x2038 = 0 ∧
      ∀ a, a ≠ 0x2030 → a ≠ 0x2038 → t.getMem a = s.getMem a := by
  have ok : pad.res.obligs s := by
    simp only [Result.obligs, pad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, dst]
    decide
  let t := pad.res.st.toState s (pad.res.pc.eval s + (site .ht1 53 - 0x1000#64))
  have mem (a : Word) : t.getMem a =
      if a = s.getReg .x10 + 56 then 0 else if a = s.getReg .x10 + 48 then 0 else s.getMem a := rfl
  simp only [dst, show (0x2000 : Word) + 56 = 0x2038 from rfl,
    show (0x2000 : Word) + 48 = 0x2030 from rfl] at mem
  refine ⟨t, symRun_reloc pad (by decide) pad_at s pc ok,
    rfl, rfl, SymState.regsPreserved (st := pad.res.st) (by decide) s _,
    ?_, ?_, ?_⟩
  · rw [mem, if_neg (by decide), if_pos rfl]
  · rw [mem, if_pos rfl]
  · intro a n0 n1
    rw [mem, if_neg n1, if_neg n0]

theorem load_pair (pc : s.pc = site m 33) (dst : s.getReg .x10 = 0x2000)
    (base : s.getReg .x28 = 0x6000) (idx : s.getReg .x21 = BitVec.ofNat 64 j) (hj : j < 22) :
    ∃ t, Steps image s (loadSteps m j) (loadSteps m j + 3) t ∧ t.pc = finish m ∧ Loaded m s t j := by
  obtain ⟨u, su, pu, p, hi, ru, lo, mid, mu⟩ := left_run pc dst base idx hj
  have packet := (ru .x10 (by decide)).trans dst
  by_cases short : padded m j = true
  · have odd : m = .ht1 := by cases m <;> first | rfl | contradiction
    subst m
    rw [if_pos short] at pu
    obtain ⟨t, ut, pt, top, rt, r0, r1, mt⟩ := pad_run pu packet
    rw [loadSteps, if_pos short]
    refine ⟨_, su.trans ut, pt, ?_, ?_, ?_, r0.trans (if_pos short).symm,
      r1.trans (if_pos short).symm, fun r hr => (rt r hr).trans (ru r hr), ?_⟩
    · rw [top, hi, combined, if_pos short]
    · rw [mt _ (by decide) (by decide), lo]
    · rw [mt _ (by decide) (by decide), mid]
    · intro a ha
      rw [mt, mu] <;> rintro rfl <;> revert ha <;> decide
  · rw [if_neg short] at pu
    obtain ⟨t, ut, pt, top, rt, r0, r1, mt⟩ := right_run pu packet p hj
    have preserved (offset : Nat) (ho : offset ≤ 40) :
        u.getMem (endpointAddr j + BitVec.ofNat 64 offset) =
        s.getMem (endpointAddr j + BitVec.ofNat 64 offset) := by
      apply mu <;> apply ne_of_apply_ne BitVec.toNat <;>
        simp [BitVec.toNat_add, endpoint_nat hj, BitVec.toNat_ofNat] <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    rw [loadSteps, if_neg short]
    refine ⟨_, (su.trans ut).of_eq rfl (by omega), pt, ?_, ?_, ?_, ?_, ?_,
      fun r hr => (rt r hr).trans (ru r hr), ?_⟩
    · rw [top, hi, combined, if_neg short]
      exact congrArg (fun w : Word => firstHigh s j ||| (w <<< (2 : Nat))) (preserved 40 le_rfl)
    · rw [mt _ (by decide) (by decide), lo]
    · rw [mt _ (by decide) (by decide), mid]
    · rw [r0, if_neg short]
      exact preserved 24 (by decide)
    · rw [r1, if_neg short]
      exact preserved 32 (by decide)
    · intro a ha
      rw [mt, mu] <;> rintro rfl <;> revert ha <;> decide

end Alias29.U2752.LowerFold
