import Uniform2752LateDirectPort
import Uniform2752LateWords
import Uniform2754LateIncompleteSeries

/-! LateFormulaPort2752. The formula bank has no private rate tables. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open _root_.Uniform2754.LateProduct
set_option autoImplicit false
set_option maxHeartbeats 1600000

def FormulaRows : Prop :=
  ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 →
    Fast.RowChecks Fast.formulaBank n u c

theorem incompleteFormula (rows : FormulaRows) :
    Late.Rows.pooled Late.incomplete ≤ 384789314 :=
  Late.Rows.weightedIncomplete_of_series fun n u c hu lo hi hc =>
    SeriesChecks.ofRows Fast.formulaValid (rows n u c hu lo hi hc)

theorem lateFormulaCore (rows : FormulaRows) : Edge.late * 10^6 ≤ 1144 := by
  have h := Late.Rows.weightedLateAt lateDirect2752 (incompleteFormula rows)
    (by decide +kernel)
  refine h.trans ?_
  change (1199570944 : ℚ) / 2^20 ≤ 1144
  norm_num

#print axioms incompleteFormula
#print axioms lateFormulaCore
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
