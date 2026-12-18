import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small32x2 : finishAt 32 2 0 = 899079881387190314872 ∧ finishAt 32 2 16 = 16721960407657178042 := by decide +kernel
#print axioms Small32x2
end Alias29.Integer
