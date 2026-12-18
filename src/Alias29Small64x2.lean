import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small64x2 : finishAt 64 2 0 = 1049926964810829163094 ∧ finishAt 64 2 16 = 16880179494609481686 := by decide +kernel
#print axioms Small64x2
end Alias29.Integer
