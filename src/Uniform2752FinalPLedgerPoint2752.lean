import Uniform2752FinalPPinnedBounds
import Alias29ContactsLedger
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
open scoped Classical
noncomputable section
theorem ratio_point2752_one_le : 1 ≤ Draw2754P.ratio point2752 := by
 unfold Draw2754P.ratio
 rw [point2752_K]
 norm_num
theorem common_nonneg (k j : ℕ) : 0 ≤ Load.common k j := by
 unfold Load.common
 positivity
theorem commonPrice_nonneg (t : Fin 3) (j : Fin 28) : 0 ≤ Load.commonPrice t j := by
 unfold Load.commonPrice
 exact mul_nonneg (Nat.cast_nonneg _) (common_nonneg _ _)
theorem sumFee_nonneg {B : Type} [Fintype B] (g : Load.Grid B) (φ : Block → ℚ) (nn : ∀ p, 0 ≤ φ p) :
  0 ≤ g.sumFee φ :=
 Finset.sum_nonneg fun u _ =>
  mul_nonneg (mul_nonneg (commonPrice_nonneg _ _) ((g.dist _ _).pos _)) (nn _)
theorem pooledCost_nonneg (c : Load.Charges) : 0 ≤ c.pooledCost := by
 unfold Load.Charges.pooledCost Load.unscaled
 exact Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _)
  (Finset.sum_nonneg fun i _ => mul_nonneg (common_nonneg _ _) (c.nn t _))
#print axioms ratio_point2752_one_le
#print axioms common_nonneg
#print axioms commonPrice_nonneg
#print axioms sumFee_nonneg
#print axioms pooledCost_nonneg
end
end Short2755.Primary.RootGame.Alias29.Reentry
