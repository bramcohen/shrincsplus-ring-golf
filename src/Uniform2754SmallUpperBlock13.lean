import Uniform2754SmallUpper130
import Uniform2754SmallUpper131
import Uniform2754SmallUpper132
import Uniform2754SmallUpper133
import Uniform2754SmallUpper134
import Uniform2754SmallUpper135
import Uniform2754SmallUpper136
import Uniform2754SmallUpper137
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w13 : whole 1 3 = goal 1 3 := by
  change stack 3 [band 1 3 0,band 1 3 1,band 1 3 2,band 1 3 3,band 1 3 4,band 1 3 5,band 1 3 6,band 1 3 7] = _
  rw [b130,b131,b132,b133,b134,b135,b136,b137]
  decide +kernel
#print axioms w13
end Uniform2754.Small.Digits.Upper
