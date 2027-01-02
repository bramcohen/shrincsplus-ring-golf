import Uniform2752InteriorJointLedgerBuild

/-! First selected rate-object check for JointLedgerCellBudget2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 512

theorem siteCapPilot_selected :
    (false, 4, 1) ∈ cases selected (2 : Fin 3) 4 := by
  apply mem_cases.mpr
  constructor <;> decide +kernel

theorem siteCapPilot :
    ArrivalSitesCap (bandRates (2 : Fin 3) 4 (false, 4, 1)) :=
  checkArrivalSites_sound _ (by decide +kernel)

#print axioms siteCapPilot_selected
#print axioms siteCapPilot
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
