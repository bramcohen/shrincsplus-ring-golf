import Uniform2754SmallUpperBlock10
import Uniform2754SmallUpperBlock11
import Uniform2754SmallUpperBlock12
import Uniform2754SmallUpperBlock13
import Uniform2754SmallUpperBlock14
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem shape1 : RowShape 1 := by
  apply assemble (by decide)
  intro m hm hz
  interval_cases m
  · exact w10
  · exact w11
  · exact w12
  · exact w13
  · exact w14
#print axioms shape1
end Uniform2754.Small.Digits.Upper
