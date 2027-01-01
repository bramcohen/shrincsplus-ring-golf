import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem q0 : tab72.left.left.validB = true := by decide +kernel
private theorem q1 : tab72.left.right.validB = true := by decide +kernel
private theorem q2 : tab72.right.left.validB = true := by decide +kernel
private theorem q3 : tab72.right.right.validB = true := by decide +kernel
theorem tab72ok : tab72.valid := Cache.valid_of_quad q0 q1 q2 q3
#print axioms tab72ok
#print axioms q0
#print axioms q1
#print axioms q2
#print axioms q3
end Alias29.FastRows
