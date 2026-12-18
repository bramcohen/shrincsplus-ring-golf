import Uniform2754SmallUpper240
import Uniform2754SmallUpper241
import Uniform2754SmallUpper242
import Uniform2754SmallUpper243
import Uniform2754SmallUpper244
import Uniform2754SmallUpper245
import Uniform2754SmallUpper246
import Uniform2754SmallUpper247
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w24 : whole 2 4 = goal 2 4 := by
  change stack 4 [band 2 4 0,band 2 4 1,band 2 4 2,band 2 4 3,band 2 4 4,band 2 4 5,band 2 4 6,band 2 4 7] = _
  rw [b240,b241,b242,b243,b244,b245,b246,b247]
  decide +kernel
#print axioms w24
end Uniform2754.Small.Digits.Upper
