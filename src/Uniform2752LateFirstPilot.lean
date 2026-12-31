import Uniform2752LateWords
import Uniform2754LateProductRowChecks

/-! Feasibility test from LateFormulaPort2752. -/
namespace Uniform2754.LateProduct.Fast
set_option maxRecDepth 45000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1000000
set_option Elab.async false

set_option profiler true in
theorem firstPilot : firstOK (zero formulaBank) 7 16 0 0 = true := by
  decide +kernel

#print axioms firstPilot
end Uniform2754.LateProduct.Fast
