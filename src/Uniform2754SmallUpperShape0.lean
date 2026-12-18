import Uniform2754SmallUpperBlock00
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
theorem shape0 : RowShape 0 := by
  apply assemble (by decide)
  intro m hm hz
  have := hz rfl
  subst m
  exact w00
#print axioms shape0
end Uniform2754.Small.Digits.Upper
