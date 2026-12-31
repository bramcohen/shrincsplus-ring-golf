import Uniform2752FinalPPinnedCells
import Uniform2752FinalPFromDrawsOffsetATrue
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open scoped Classical
noncomputable section
theorem regular_cellsT {qFee : Rates} {R a : ℚ}
  (h : ∀ k i, tableRead Draw2754P.trueDirectFee k i ≤ qFee k i)
  (hr : Draw2754P.ratio point2752 * tableCost qFee + R ≤ a/10^6) :
  Draw2754P.ratio point2752 * actualGrid.sumFee Draw2754P.trueDirectFee + R ≤ a/10^6 := by
 have := mul_le_mul_of_nonneg_left (sumFee_le_cells h) ratio_point2752_nonneg
 linarith
#print axioms regular_cellsT
end
end Short2755.Primary.RootGame.Alias29.Reentry
