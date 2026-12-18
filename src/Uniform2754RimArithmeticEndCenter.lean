import Uniform2754RimArithmeticDefCenter

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Separate the two selection parities before extracting a digit, so
negative lower coefficients never borrow from the requested digit. -/
def centerPacked (c i : ℕ) : ℤ :=
  centerDigit c i (centerLiteral c false) (centerLiteral c true)

theorem centerPacked_eq (c i : ℕ) (hc : c ≤ 78) :
    centerPacked c i = centerKernel c i := by
  rw [centerPacked, centerLiteral_eq c false hc, centerLiteral_eq c true hc]
  apply centerDigit_eq abCompressed _ c i hc
  intro p g
  rw [abCompressed_eq, abLookup_eq, List.map_map]
  rfl

#print axioms centerPacked_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
