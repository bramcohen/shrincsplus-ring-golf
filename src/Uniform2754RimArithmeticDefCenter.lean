import Uniform2754RimArithmeticDefCompress
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def centerPair (c : ℕ) := (centerBy abCompressed c false,centerBy abCompressed c true)

def centerPairs (c : ℕ) := if c ≤ 78 then centerPair c else (0,0)

theorem centerPairs_eq (c : ℕ) (hc : c ≤ 78) : centerPairs c = centerPair c := if_pos hc

theorem centerPairs_zero (c : ℕ) (hc : 78 < c) : centerPairs c = (0,0) :=
  if_neg (Nat.not_le.mpr hc)

#print axioms centerPairs_eq
#print axioms centerPairs_zero
def centerLiteral (c : ℕ) (odd : Bool) : ℕ :=
  if odd then (centerPairs c).2 else (centerPairs c).1

theorem centerLiteral_eq (c : ℕ) (odd : Bool) (hc : c ≤ 78) :
    centerLiteral c odd = centerBy abCompressed c odd := by
  rw [centerLiteral,centerPairs_eq _ hc]
  cases odd <;> rfl

#print axioms centerLiteral_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
