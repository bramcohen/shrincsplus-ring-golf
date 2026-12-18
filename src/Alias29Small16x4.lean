import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small16x4 : finishAt 16 4 0 = 5787043453774259586037470 ∧ finishAt 16 4 16 = 416665005167526573630635 := by decide +kernel
#print axioms Small16x4
end Alias29.Integer
