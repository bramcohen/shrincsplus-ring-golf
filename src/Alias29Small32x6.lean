import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1300000
theorem Small32x6 : finishAt 32 6 0 = 202392187873620898175964221176 ∧ finishAt 32 6 16 = 24323023202416442921838724954 := by decide +kernel
#print axioms Small32x6
end Alias29.Integer
