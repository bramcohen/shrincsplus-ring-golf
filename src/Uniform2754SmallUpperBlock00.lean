import Uniform2754SmallUpper000
import Uniform2754SmallUpper001
import Uniform2754SmallUpper002
import Uniform2754SmallUpper003
import Uniform2754SmallUpper004
import Uniform2754SmallUpper005
import Uniform2754SmallUpper006
import Uniform2754SmallUpper007
import Uniform2754SmallUpper008
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w00 : whole 0 0 = goal 0 0 := by
  change stack 0 [band 0 0 0,band 0 0 1,band 0 0 2,band 0 0 3,band 0 0 4,band 0 0 5,band 0 0 6,band 0 0 7,band 0 0 8] = _
  rw [b000,b001,b002,b003,b004,b005,b006,b007,b008]
  decide +kernel
#print axioms w00
end Uniform2754.Small.Digits.Upper
