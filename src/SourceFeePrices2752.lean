import SourceFeeGrid2752

/-! SourceLean2752.md, Pay the assignment divisor exactly once. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees

def roundedPrices : Prices where
  plus q K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * coarse q K s p y * thermalGrid q K j b c p l s y
  empty q K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * emptyRear q K s p y * thermalGrid q K j b c p l s y
  fine q d m v K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * FoldFees.fine q d m v K (j+b) s p y *
      thermalGrid q K j b c p l s y

theorem valid : roundedPrices.Valid := by
  refine ⟨fun q K j b c p l h => (intPrices_valid.1 q K j b c p l h).trans ?_,
    fun q K j b c p l => (intPrices_valid.2.1 q K j b c p l).trans ?_,
    fun q d m v K j b c p l hm h => (intPrices_valid.2.2 q d m v K j b c p l hm h).trans ?_⟩
  · refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coarse_le q K s p y) (Nat.cast_nonneg _))
      (thermalGrid_nonneg ..)
  · refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (empty_le q K s p y) (Nat.cast_nonneg _))
      (thermalGrid_nonneg ..)
  · refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fine_le q d m v K (j+b) s p y) (Nat.cast_nonneg _))
      (thermalGrid_nonneg ..)

theorem upper (t : Fin 28) (lo : 3 ≤ t.val+1) :
    commonPairRow t ≤ commonPairRowP roundedPrices t :=
  commonPairRow_le_P valid t lo

#print axioms valid
#print axioms upper
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
