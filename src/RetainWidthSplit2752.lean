import RetainSourceDefs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bulk.Capped (grid validated)
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light (Setup)
open WarmCore.Intake.Light.Stream (Saved)
open scoped Classical
noncomputable section
set_option autoImplicit false

def widthCost (S : Thresholds) (t : Fin 28) (i : Fin 3) : ℚ :=
  ∑ p ∈ range 8, piece S t i p

theorem splitWidths (S : Thresholds) (t : Fin 28) (lo : 3 ≤ t.val+1) :
    (∑ p ∈ range 8, subtotal grid S t p) = ∑ i, widthCost S t i := by
  unfold widthCost
  symm
  rw [Finset.sum_comm]
  symm
  apply sum_congr rfl
  intro p _
  unfold subtotal
  rw [if_neg (show ¬ t.val+1 ≤ 2 by omega), Finset.sum_mul]
  rfl

theorem glue (S : Thresholds) (t : Fin 28) (a b c n : ℕ)
    (lo : 3 ≤ t.val+1)
    (structural : joined t ≤ ∑ p ∈ range 8, subtotal grid S t p)
    (ha : widthCost S t 0 ≤ (a : ℚ)/10^9)
    (hb : widthCost S t 1 ≤ (b : ℚ)/10^9)
    (hc : widthCost S t 2 ≤ (c : ℚ)/10^9)
    (total : a+b+c = n) : joined t ≤ (n : ℚ)/10^9 := by
  rw [splitWidths S t lo, Fin.sum_univ_three] at structural
  refine structural.trans ((add_le_add (add_le_add ha hb) hc).trans_eq ?_)
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, total]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
