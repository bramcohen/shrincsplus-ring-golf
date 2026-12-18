import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small16x3 : finishAt 16 3 0 = 88378005501065968474416 ∧ finishAt 16 3 16 = 3813979025261930000710 := by decide +kernel
#print axioms Small16x3
end Alias29.Integer
