import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem q0 : tab600.left.left.validB = true := by decide +kernel
private theorem q1 : tab600.left.right.validB = true := by decide +kernel
private theorem q2 : tab600.right.left.validB = true := by decide +kernel
private theorem q3 : tab600.right.right.validB = true := by decide +kernel
theorem tab600ok : tab600.valid := Cache.valid_of_quad q0 q1 q2 q3
#print axioms tab600ok
#print axioms q0
#print axioms q1
#print axioms q2
#print axioms q3
end Alias29.FastRows
