import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem q0 : tab936.left.left.validB = true := by decide +kernel
private theorem q1 : tab936.left.right.validB = true := by decide +kernel
private theorem q2 : tab936.right.left.validB = true := by decide +kernel
private theorem q3 : tab936.right.right.validB = true := by decide +kernel
theorem tab936ok : tab936.valid := Cache.valid_of_quad q0 q1 q2 q3
#print axioms tab936ok
end Alias29.FastRows
