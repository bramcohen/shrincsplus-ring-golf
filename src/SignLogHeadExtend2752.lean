import SignLogHeadAppend2752

/-! See docs/reduction/SignLogHeadAppend2752.md. -/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {im : Image} {s t u : MachineState} {p q endSlot : Word} {xs : List Word} {r : Nat}

open scoped Classical

theorem Chain.terminal (a : Chain s q xs endSlot) :
    accessValid endSlot 4 = true ∧ pointer s endSlot = 0 := by
  induction a with
  | nil valid zero => exact ⟨valid,zero⟩
  | cons _ _ _ _ ih => exact ih

private theorem aligned (a : accessValid q 4 = true) : q.toNat % 4 = 0 := by
  unfold accessValid at a
  exact of_decide_eq_true (Bool.and_eq_true.mp a).2

theorem other_link (atEnd : accessValid endSlot 4 = true) (atSlot : accessValid q 4 = true)
    (apart : endSlot ≠ q) (value : BitVec 32) :
    pointer (s.setWord32 endSlot value) q = pointer s q := by
  unfold pointer
  rw [WordMem.getWord32_setWord32_ne s _ _ _ (aligned atEnd) (aligned atSlot) apart]

structure Pending (s : MachineState) (endSlot p : Word) : Prop where
  node : Node p
  fits : (p.truncate 32).zeroExtend 64 = p
  apart : endSlot ≠ p+28
  zero : pointer s (p+28) = 0

theorem Chain.extend (a : Chain s q xs endSlot) (pending : Pending s endSlot p) :
    Chain (s.setWord32 endSlot (p.truncate 32)) q (xs ++ [p]) (p+28) := by
  induction a with
  | nil valid zero =>
    refine .cons valid ?_ pending.node (.nil pending.node.link ?_)
    · unfold pointer
      rw [WordMem.getWord32_setWord32_same]
      exact pending.fits
    · exact (other_link valid pending.node.link pending.apart _).trans pending.zero
  | @cons a x d ys valid read node tail ih =>
    obtain ⟨dest,zero⟩ := tail.terminal
    have apart : d ≠ a := by
      intro e
      subst a
      exact node.nonzero (read.symm.trans zero)
    exact .cons valid ((other_link dest valid apart _).trans read) node (ih pending)

theorem Outcome.extended (out : Outcome s t endSlot xs r)
    (a : Chain s q xs endSlot) (pending : Pending s endSlot (s.getReg .x8))
    (ok : Accept s xs r) : Chain t q (xs ++ [s.getReg .x8]) (s.getReg .x8+28) :=
  (a.extend pending).keep (out.saved ok).2

theorem Outcome.unchanged (out : Outcome s t endSlot xs r)
    (a : Chain s q xs endSlot) (bad : ¬Accept s xs r) : Chain t q xs endSlot :=
  a.keep (out.miss bad).2

end Alias29.U2752.LogHeads.Append
