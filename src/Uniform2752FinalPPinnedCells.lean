import Uniform2752FinalPPinnedBounds92

/-!
Statement and proofs; built by the lead before landing.

Statement first. The planless pinned bounds at `point2752`, from per-cell rate tables `qMean qFee : Rates` (`Rates = Fin 3 -> Fin 28 -> Q`, as `quoteDiag`):
* `cellMean (qMean) : forall k i, tableRead Load.linearFee k i <= qMean k i` and `cellFee (qFee) : forall k i, tableRead Load.directFee k i <= qFee k i`
  are the two cell hypotheses, stated as the `Certified P` route supplied them (`firstCellRate`: `tableRead Load.linearFee k i <= repairRate k i + quoteFirst P k i`;
  `tableDirect` through `cellDirect`: `tableRead Load.directFee k i <= repairRate k i + quoteOwners P k i`), with the table `qMean = repairRate + quoteFirst P`,
  `qFee = repairRate + quoteOwners P` replaced by arbitrary tables; `tableRead f k i` is the cell expectation of `f` over `Build k (i+1)`.
* `sumFee_le_cells {f} {q : Rates} (h : forall k i, tableRead f k i <= q k i) : actualGrid.sumFee f <= tableCost q` (from `tableSplit`, `tableMono`).
* `mean_cells (h) (hm : ratio point2752 * tableCost qMean <= 40000/10^6) : ratio point2752 * actualGrid.sumFee Load.linearFee <= 40000/10^6`.
* `regular_cells {R a} (h) (hr : ratio point2752 * tableCost qFee + R <= a/10^6) : ratio point2752 * actualGrid.sumFee Load.directFee + R <= a/10^6`.
`high` is `high_point2752_92` (already planless: `Tail2754.reducedHeavy`).

Adapted from Uniform2752FinalPPinnedBounds (`mean_point2752`, `regular_point2752`); changes: `tableFirst cert` and `tableDirect cert` are replaced by the cell hypotheses
and `tableMono`/`tableSplit`; scaled totals are those of `qMean`, `qFee` (so a Plan is not needed). Hypotheses: `hm`, `hr` are the open scaled totals (status (c)),
the cell hypotheses are the per-cell obligations (c). Joint satisfiability: `qMean k i := tableRead Load.linearFee k i` makes the cell hypothesis `le_rfl`; `hm` is then
the true mean bound of the candidate's table, not claimed.
-/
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

theorem regular_cells {qFee : Rates} {R a : ℚ} (h : ∀ k i, tableRead Load.directFee k i ≤ qFee k i)
    (hr : Draw2754P.ratio point2752 * tableCost qFee + R ≤ a/10^6) :
    Draw2754P.ratio point2752 * actualGrid.sumFee Load.directFee + R ≤ a/10^6 := by
  have := mul_le_mul_of_nonneg_left (sumFee_le_cells h) ratio_point2752_nonneg
  linarith

#print axioms sumFee_le_cells
#print axioms mean_cells
#print axioms regular_cells
end
end Short2755.Primary.RootGame.Alias29.Reentry
