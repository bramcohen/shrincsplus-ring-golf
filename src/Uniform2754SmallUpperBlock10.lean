import Uniform2754SmallUpper100
import Uniform2754SmallUpper101
import Uniform2754SmallUpper102
import Uniform2754SmallUpper103
import Uniform2754SmallUpper104
import Uniform2754SmallUpper105
import Uniform2754SmallUpper106
import Uniform2754SmallUpper107
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w10 : whole 1 0 = goal 1 0 := by
  change stack 0 [band 1 0 0,band 1 0 1,band 1 0 2,band 1 0 3,band 1 0 4,band 1 0 5,band 1 0 6,band 1 0 7] = _
  rw [b100,b101,b102,b103,b104,b105,b106,b107]
  decide +kernel
#print axioms w10
end Uniform2754.Small.Digits.Upper
