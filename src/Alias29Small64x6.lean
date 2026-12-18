import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small64x6 : finishAt 64 6 0 = 3519649364821220864450045836672 ∧ finishAt 64 6 16 = 372324478406326840192023652564 := by decide +kernel
#print axioms Small64x6
end Alias29.Integer
