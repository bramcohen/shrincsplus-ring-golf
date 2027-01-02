import Uniform2752RetainDeckConsumer
import Uniform2752LocalFourM1

/-! Conditional direct and retain bounds. See docs/reduction/RetainAssembly2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Retain2752 (commonPairRow zRow_le_commonPairRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem retainOfCommonBudget (rows : CommonPairRows) {T : ℚ}
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T)
    (budget : 1016573717 / 10^6 + T ≤ 1136) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retainOfCommonDeckBudget rows (Radius.naturalChecked (R := gridUnit) (by decide))
    terminal budget

theorem retainOfCommon (rows : CommonPairRows)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retainOfCommonBudget rows terminal (by norm_num)

#print axioms retainOfCommon

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
