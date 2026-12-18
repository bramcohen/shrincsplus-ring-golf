import Uniform2754SmallUpper330
import Uniform2754SmallUpper331
import Uniform2754SmallUpper332
import Uniform2754SmallUpper333
import Uniform2754SmallUpper334
import Uniform2754SmallUpper335
import Uniform2754SmallUpper336
import Uniform2754SmallUpper337
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w33 : whole 3 3 = goal 3 3 := by
  change stack 3 [band 3 3 0,band 3 3 1,band 3 3 2,band 3 3 3,band 3 3 4,band 3 3 5,band 3 3 6,band 3 3 7] = _
  rw [b330,b331,b332,b333,b334,b335,b336,b337]
  decide +kernel
#print axioms w33
end Uniform2754.Small.Digits.Upper
