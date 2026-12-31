import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small64x3 : finishAt 64 3 0 = 415699705579281792588141 ∧ finishAt 64 3 16 = 13744278114019702526506 := by decide +kernel
#print axioms Small64x3
end Alias29.Integer

-- probe untimed40 1231
