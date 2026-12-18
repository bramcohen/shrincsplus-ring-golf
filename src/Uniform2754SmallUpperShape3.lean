import Uniform2754SmallUpperBlock30
import Uniform2754SmallUpperBlock31
import Uniform2754SmallUpperBlock32
import Uniform2754SmallUpperBlock33
import Uniform2754SmallUpperBlock34
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem shape3 : RowShape 3 := by
  apply assemble (by decide)
  intro m hm hz
  interval_cases m
  · exact w30
  · exact w31
  · exact w32
  · exact w33
  · exact w34
#print axioms shape3
end Uniform2754.Small.Digits.Upper
