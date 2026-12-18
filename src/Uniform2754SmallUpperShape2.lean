import Uniform2754SmallUpperBlock20
import Uniform2754SmallUpperBlock21
import Uniform2754SmallUpperBlock22
import Uniform2754SmallUpperBlock23
import Uniform2754SmallUpperBlock24
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem shape2 : RowShape 2 := by
  apply assemble (by decide)
  intro m hm hz
  interval_cases m
  · exact w20
  · exact w21
  · exact w22
  · exact w23
  · exact w24
#print axioms shape2
end Uniform2754.Small.Digits.Upper
