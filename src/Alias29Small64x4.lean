import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small64x4 : finishAt 64 4 0 = 103478306743575142328771784 ∧ finishAt 64 4 16 = 5657030919745779445817771 := by decide +kernel
#print axioms Small64x4
end Alias29.Integer
