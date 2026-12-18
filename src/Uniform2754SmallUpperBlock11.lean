import Uniform2754SmallUpper110
import Uniform2754SmallUpper111
import Uniform2754SmallUpper112
import Uniform2754SmallUpper113
import Uniform2754SmallUpper114
import Uniform2754SmallUpper115
import Uniform2754SmallUpper116
import Uniform2754SmallUpper117
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w11 : whole 1 1 = goal 1 1 := by
  change stack 1 [band 1 1 0,band 1 1 1,band 1 1 2,band 1 1 3,band 1 1 4,band 1 1 5,band 1 1 6,band 1 1 7] = _
  rw [b110,b111,b112,b113,b114,b115,b116,b117]
  decide +kernel
#print axioms w11
end Uniform2754.Small.Digits.Upper
