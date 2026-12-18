import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small16x6 : finishAt 16 6 0 = 13219873580063476353486005584 ∧ finishAt 16 6 16 = 1811328202065799451568516400 := by decide +kernel
#print axioms Small16x6
end Alias29.Integer
