import Uniform2754SmallUpper300
import Uniform2754SmallUpper301
import Uniform2754SmallUpper302
import Uniform2754SmallUpper303
import Uniform2754SmallUpper304
import Uniform2754SmallUpper305
import Uniform2754SmallUpper306
import Uniform2754SmallUpper307
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w30 : whole 3 0 = goal 3 0 := by
  change stack 0 [band 3 0 0,band 3 0 1,band 3 0 2,band 3 0 3,band 3 0 4,band 3 0 5,band 3 0 6,band 3 0 7] = _
  rw [b300,b301,b302,b303,b304,b305,b306,b307]
  decide +kernel
#print axioms w30
end Uniform2754.Small.Digits.Upper
