import Uniform2754ChainLateProofDpBill
import Uniform2754LateRowParts
import Uniform2754ChainLateProofSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
namespace Rows

/-- The recurrence can use a different bucket policy at each profile. -/
abbrev DpMode := Fin 44 → Fin 3 → Fin 28 → Profile → Bool

def dpBill (mode : DpMode) (j : Fin 44) (k : Fin 3) (i : Fin 28) : ℚ :=
  profileBill j k i (StopCover.dpMass k (i.val+1) j.val (mode j k i))

/-- Only the 447 rows with a projected part need a numerical comparison. -/
def DpFits (B : Budget) (mode : DpMode := fun _ _ _ _ => false) : Prop :=
  ∀ j k i, Row j i → needsProjection j i → dpBill mode j k i ≤ B.proj j k i

theorem projected_le_dpBill (mode : DpMode) (j : Fin 44) (k : Fin 3) (i : Fin 28)
    (r : Row j i) (np : needsProjection j i) :
    projected j k i ≤ dpBill mode j k i := by
  have bound := fromDpMass j k i r.1 (mode j k i)
  simp only [reduced j k i r.1, if_pos np] at bound
  exact le_of_add_le_add_left (le_of_add_le_add_right bound)

theorem projFits_of_dp {B : Budget} {mode : DpMode} (bill : DpFits B mode) :
    ProjFits B := by
  intro j k i r
  by_cases np : needsProjection j i
  · exact (projected_le_dpBill mode j k i r np).trans (bill j k i r np)
  rw [projectedZero j k i r.1 np]
  exact Nat.cast_nonneg _

theorem cell_of_dp {B : Budget} {mode : DpMode} {T : Fin 44 → Fin 3 → Fin 28 → ℕ}
    (alloc : Allocates B T) (directFits : DirectFits B) (bill : DpFits B mode)
    (incFits : IncFits B) (j : Fin 44) (k : Fin 3) (i : Fin 28) (r : Row j i) :
    cell j k i ≤ T j k i := by
  rw [splitCell]
  exact rowOfParts B T alloc directFits (projFits_of_dp bill) incFits j k i r

#print axioms projected_le_dpBill
#print axioms projFits_of_dp
#print axioms cell_of_dp
end Rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
