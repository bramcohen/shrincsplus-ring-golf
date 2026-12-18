import Uniform2754SmallUpper140
import Uniform2754SmallUpper141
import Uniform2754SmallUpper142
import Uniform2754SmallUpper143
import Uniform2754SmallUpper144
import Uniform2754SmallUpper145
import Uniform2754SmallUpper146
import Uniform2754SmallUpper147
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w14 : whole 1 4 = goal 1 4 := by
  change stack 4 [band 1 4 0,band 1 4 1,band 1 4 2,band 1 4 3,band 1 4 4,band 1 4 5,band 1 4 6,band 1 4 7] = _
  rw [b140,b141,b142,b143,b144,b145,b146,b147]
  decide +kernel
#print axioms w14
end Uniform2754.Small.Digits.Upper
