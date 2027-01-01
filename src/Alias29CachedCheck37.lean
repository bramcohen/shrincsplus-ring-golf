import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem q0 : tab888.left.left.validB = true := by decide +kernel
private theorem q1 : tab888.left.right.validB = true := by decide +kernel
private theorem q2 : tab888.right.left.validB = true := by decide +kernel
private theorem q3 : tab888.right.right.validB = true := by decide +kernel
theorem tab888ok : tab888.valid := Cache.valid_of_quad q0 q1 q2 q3
#print axioms tab888ok
end Alias29.FastRows
