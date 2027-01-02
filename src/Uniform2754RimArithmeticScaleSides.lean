import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000
def nearRows : List ℕ := eval% (guardRanks.map fun g => side g .near)
theorem nearRows_eq : (guardRanks.map fun g => side g .near) = nearRows := by decide +kernel
#print axioms nearRows_eq
def farRows : List ℕ := eval% (guardRanks.map fun g => side g .far)
theorem farRows_eq : (guardRanks.map fun g => side g .far) = farRows := by decide +kernel
#print axioms farRows_eq
def targetRows : List ℕ := eval% (guardRanks.map fun g => side g .target)
theorem targetRows_eq : (guardRanks.map fun g => side g .target) = targetRows := by decide +kernel
#print axioms targetRows_eq
def siblingRows : List ℕ := eval% (guardRanks.map fun g => side g .sibling)
theorem siblingRows_eq : (guardRanks.map fun g => side g .sibling) = siblingRows := by decide +kernel
#print axioms siblingRows_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
