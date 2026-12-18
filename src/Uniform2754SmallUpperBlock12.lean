import Uniform2754SmallUpper120
import Uniform2754SmallUpper121
import Uniform2754SmallUpper122
import Uniform2754SmallUpper123
import Uniform2754SmallUpper124
import Uniform2754SmallUpper125
import Uniform2754SmallUpper126
import Uniform2754SmallUpper127
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w12 : whole 1 2 = goal 1 2 := by
  change stack 2 [band 1 2 0,band 1 2 1,band 1 2 2,band 1 2 3,band 1 2 4,band 1 2 5,band 1 2 6,band 1 2 7] = _
  rw [b120,b121,b122,b123,b124,b125,b126,b127]
  decide +kernel
#print axioms w12
end Uniform2754.Small.Digits.Upper
