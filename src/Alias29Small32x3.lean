import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small32x3 : finishAt 32 3 0 = 182455377775269742918776 ∧ finishAt 32 3 16 = 7002186751877331212878 := by decide +kernel
#print axioms Small32x3
end Alias29.Integer
