import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem q0 : tab192.left.left.validB = true := by decide +kernel
private theorem q1 : tab192.left.right.validB = true := by decide +kernel
private theorem q2 : tab192.right.left.validB = true := by decide +kernel
private theorem q3 : tab192.right.right.validB = true := by decide +kernel
theorem tab192ok : tab192.valid := Cache.valid_of_quad q0 q1 q2 q3
#print axioms tab192ok
end Alias29.FastRows
