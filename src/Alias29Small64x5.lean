import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small64x5 : finishAt 64 5 0 = 20495483667261474849077945083 ∧ finishAt 64 5 16 = 1625372397020174780592439434 := by decide +kernel
#print axioms Small64x5
end Alias29.Integer
