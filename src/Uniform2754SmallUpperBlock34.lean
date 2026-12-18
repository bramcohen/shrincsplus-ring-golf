import Uniform2754SmallUpper340
import Uniform2754SmallUpper341
import Uniform2754SmallUpper342
import Uniform2754SmallUpper343
import Uniform2754SmallUpper344
import Uniform2754SmallUpper345
import Uniform2754SmallUpper346
import Uniform2754SmallUpper347
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem w34 : whole 3 4 = goal 3 4 := by
  change stack 4 [band 3 4 0,band 3 4 1,band 3 4 2,band 3 4 3,band 3 4 4,band 3 4 5,band 3 4 6,band 3 4 7] = _
  rw [b340,b341,b342,b343,b344,b345,b346,b347]
  decide +kernel
#print axioms w34
end Uniform2754.Small.Digits.Upper
