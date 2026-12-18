import Uniform2754SmallUpper320
import Uniform2754SmallUpper321
import Uniform2754SmallUpper322
import Uniform2754SmallUpper323
import Uniform2754SmallUpper324
import Uniform2754SmallUpper325
import Uniform2754SmallUpper326
import Uniform2754SmallUpper327
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w32 : whole 3 2 = goal 3 2 := by
  change stack 2 [band 3 2 0,band 3 2 1,band 3 2 2,band 3 2 3,band 3 2 4,band 3 2 5,band 3 2 6,band 3 2 7] = _
  rw [b320,b321,b322,b323,b324,b325,b326,b327]
  decide +kernel
#print axioms w32
end Uniform2754.Small.Digits.Upper
