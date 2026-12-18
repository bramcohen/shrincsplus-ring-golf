import Uniform2754SmallUpper210
import Uniform2754SmallUpper211
import Uniform2754SmallUpper212
import Uniform2754SmallUpper213
import Uniform2754SmallUpper214
import Uniform2754SmallUpper215
import Uniform2754SmallUpper216
import Uniform2754SmallUpper217
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w21 : whole 2 1 = goal 2 1 := by
  change stack 1 [band 2 1 0,band 2 1 1,band 2 1 2,band 2 1 3,band 2 1 4,band 2 1 5,band 2 1 6,band 2 1 7] = _
  rw [b210,b211,b212,b213,b214,b215,b216,b217]
  decide +kernel
#print axioms w21
end Uniform2754.Small.Digits.Upper
