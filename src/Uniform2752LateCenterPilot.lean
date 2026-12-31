import Uniform2752LateWords
import Uniform2754LateProductRowChecks

/-! Feasibility test from LateFormulaPort2752. -/
namespace Uniform2754.LateProduct.Fast
set_option maxRecDepth 45000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1000000
set_option Elab.async false

set_option profiler true in
theorem centerPilot : formulaDigit 64 2 14 14 false 904 =
    68481214782405435013672331532017143681463306702889702344426323445961075074873112146708588644188126944 := by
  decide +kernel

#print axioms centerPilot
end Uniform2754.LateProduct.Fast
