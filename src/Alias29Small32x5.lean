import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small32x5 : finishAt 32 5 0 = 2328004687385870005999352883 ∧ finishAt 32 5 16 = 211529971053588671465192544 := by decide +kernel
#print axioms Small32x5
end Alias29.Integer
