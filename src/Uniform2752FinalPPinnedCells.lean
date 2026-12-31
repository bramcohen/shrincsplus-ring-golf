import Uniform2752FinalPPinnedBounds92
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open scoped Classical
noncomputable section
theorem sumFee_le_cells {f : Block → ℚ} {q : Rates} (h : ∀ k i, tableRead f k i ≤ q k i) :
  actualGrid.sumFee f ≤ tableCost q := by
 rw [tableSplit]
 exact tableMono h
theorem mean_cells {qMean : Rates} (h : ∀ k i, tableRead Load.linearFee k i ≤ qMean k i)
  (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6) :
  Draw2754P.ratio point2752 * actualGrid.sumFee Load.linearFee ≤ 40000/10^6 :=
 (mul_le_mul_of_nonneg_left (sumFee_le_cells h) ratio_point2752_nonneg).trans hm
#print axioms sumFee_le_cells
#print axioms mean_cells
end
end Short2755.Primary.RootGame.Alias29.Reentry
