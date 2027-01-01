import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem q0 : tab288.left.left.validB = true := by decide +kernel
private theorem q1 : tab288.left.right.validB = true := by decide +kernel
private theorem q2 : tab288.right.left.validB = true := by decide +kernel
private theorem q3 : tab288.right.right.validB = true := by decide +kernel
theorem tab288ok : tab288.valid := Cache.valid_of_quad q0 q1 q2 q3
#print axioms tab288ok
end Alias29.FastRows
