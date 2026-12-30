import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticLinearBlock
import Uniform2754RimArithmeticScaleOne
import Uniform2754RimArithmeticDefOne
import Uniform2754RimArithmeticColumn
import Uniform2754RimArithmeticScaleCenter
import Uniform2754RimArithmeticOneData
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
namespace TrialOneMade
open Pool
def earlyCenter (i : ℕ) := centerValues[i]?.getD 0
def earlyOne (i : ℕ) := oneGuardValues[i]?.getD 0
def laterZero : List ℤ := eval% (List.range 79).map (columnStep centerPacked earlyCenter)
def laterOne : List ℤ := eval% (List.range 78).map (step centerPacked costPacked massOne 56 earlyCenter earlyOne)
end TrialOneMade
theorem sameOneMade : (TrialOneMade.laterZero, TrialOneMade.laterOne) = (laterZero, laterOne) := rfl
#print axioms sameOneMade
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
