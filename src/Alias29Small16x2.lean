import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small16x2 : finishAt 16 2 0 = 835560911327666680040 ∧ finishAt 16 2 16 = 16681904372630104920 := by decide +kernel
#print axioms Small16x2
end Alias29.Integer
