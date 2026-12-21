import Uniform2754OrderedCoverage
import Uniform2754OrderedMenuOfCoverage
/-!
UNTESTED (not built by the author), and it may FAIL: this is the evaluation of `Coverage` on the archived table.
If it fails, the table does not project every cell with load 54..73 at dates 27..32, and the ordered menu needs a
higher load cap for them (or those rows must be added).  Kept apart from `OrderedCoverage` so the failure is
isolated.  Consumer: closes the load side of the `menu` hypothesis for `j = 26..31` if it holds.

No `sorry`.
-/
namespace Uniform2754.PriceBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

theorem coverage_holds : Coverage := by
  decide +kernel

theorem size_coverage_holds : SizeCoverage := by
  decide +kernel

#print axioms coverage_holds
#print axioms size_coverage_holds

end Uniform2754.PriceBridge
