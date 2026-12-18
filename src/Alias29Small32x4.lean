import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small32x4 : finishAt 32 4 0 = 23150468916714385390274494 ∧ finishAt 32 4 16 = 1461488684819470487150889 := by decide +kernel
#print axioms Small32x4
end Alias29.Integer
