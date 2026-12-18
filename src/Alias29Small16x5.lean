import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small16x5 : finishAt 16 5 0 = 298219556661317004568843483 ∧ finishAt 16 5 16 = 30975347607160079319200244 := by decide +kernel
#print axioms Small16x5
end Alias29.Integer
