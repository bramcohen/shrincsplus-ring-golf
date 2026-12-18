import Uniform2754SmallUpper200
import Uniform2754SmallUpper201
import Uniform2754SmallUpper202
import Uniform2754SmallUpper203
import Uniform2754SmallUpper204
import Uniform2754SmallUpper205
import Uniform2754SmallUpper206
import Uniform2754SmallUpper207
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w20 : whole 2 0 = goal 2 0 := by
  change stack 0 [band 2 0 0,band 2 0 1,band 2 0 2,band 2 0 3,band 2 0 4,band 2 0 5,band 2 0 6,band 2 0 7] = _
  rw [b200,b201,b202,b203,b204,b205,b206,b207]
  decide +kernel
#print axioms w20
end Uniform2754.Small.Digits.Upper
