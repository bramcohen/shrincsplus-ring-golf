import Uniform2752FinalPPinnedCells
import Uniform2752FinalPFromDrawsOffsetATrue

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPPinnedCells.lean` (on main): `regular_cells`. The landed statement that used `Load.directFee` is `regular_cells`
(`h : forall k i, tableRead Load.directFee k i <= qFee k i` gives `ratio point2752 * actualGrid.sumFee Load.directFee + R <= a/10^6`). The new one replaces it:
`regular_cellsT {qFee R a} (h : forall k i, tableRead Draw2754P.trueDirectFee k i <= qFee k i) (hr : ratio point2752 * tableCost qFee + R <= a/10^6) :
ratio point2752 * actualGrid.sumFee Draw2754P.trueDirectFee + R <= a/10^6` (the same proof: `sumFee_le_cells`, `mul_le_mul_of_nonneg_left`, `linarith`).
`sumFee_le_cells`, `mean_cells` are reused. Hypotheses: the table `qFee` bounds the cell values of `trueDirectFee` (a numeric item per cell, the math worker's table), and `hr`.
Joint satisfiability: `qFee k i := tableRead trueDirectFee k i`, `a := 10^6*(ratio point2752*tableCost qFee + R)`.
-/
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
