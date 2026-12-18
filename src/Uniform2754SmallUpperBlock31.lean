import Uniform2754SmallUpper310
import Uniform2754SmallUpper311
import Uniform2754SmallUpper312
import Uniform2754SmallUpper313
import Uniform2754SmallUpper314
import Uniform2754SmallUpper315
import Uniform2754SmallUpper316
import Uniform2754SmallUpper317
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w31 : whole 3 1 = goal 3 1 := by
  change stack 1 [band 3 1 0,band 3 1 1,band 3 1 2,band 3 1 3,band 3 1 4,band 3 1 5,band 3 1 6,band 3 1 7] = _
  rw [b310,b311,b312,b313,b314,b315,b316,b317]
  decide +kernel
#print axioms w31
end Uniform2754.Small.Digits.Upper
