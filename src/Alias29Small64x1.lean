import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small64x1 : finishAt 64 1 0 = 545315917811036 ∧ finishAt 64 1 16 = 37603 := by decide +kernel
#print axioms Small64x1
end Alias29.Integer
