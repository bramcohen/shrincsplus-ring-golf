import Uniform2754SmallUpper220
import Uniform2754SmallUpper221
import Uniform2754SmallUpper222
import Uniform2754SmallUpper223
import Uniform2754SmallUpper224
import Uniform2754SmallUpper225
import Uniform2754SmallUpper226
import Uniform2754SmallUpper227
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w22 : whole 2 2 = goal 2 2 := by
  change stack 2 [band 2 2 0,band 2 2 1,band 2 2 2,band 2 2 3,band 2 2 4,band 2 2 5,band 2 2 6,band 2 2 7] = _
  rw [b220,b221,b222,b223,b224,b225,b226,b227]
  decide +kernel
#print axioms w22
end Uniform2754.Small.Digits.Upper
