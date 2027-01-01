import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem q0 : tab456.left.left.validB = true := by decide +kernel
private theorem q1 : tab456.left.right.validB = true := by decide +kernel
private theorem q2 : tab456.right.left.validB = true := by decide +kernel
private theorem q3 : tab456.right.right.validB = true := by decide +kernel
theorem tab456ok : tab456.valid := Cache.valid_of_quad q0 q1 q2 q3
#print axioms tab456ok
#print axioms q0
#print axioms q1
#print axioms q2
#print axioms q3
end Alias29.FastRows
