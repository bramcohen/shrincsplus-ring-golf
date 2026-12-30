import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleTwo
import Uniform2754RimArithmeticDoubleStep
import Uniform2754RimArithmeticDefDouble
import Uniform2754RimArithmeticDefSide
import Uniform2754RimArithmeticEndSecond
import Uniform2754RimArithmeticScaleStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
namespace TrialScaleBuilt
open Pool
def lateTwo (i : ℕ) := twoGuardValues[i]?.getD 0
def lateSide (i : ℕ) := sideGuardValues[i]?.getD 0
def laterTwo : List ℤ := eval% (List.range 77).map (twoStep centerPacked massOne massDouble costOne lastPacked 56 g0 g1 lateTwo lateSide lateSide)
def laterSide : List ℤ := eval% (List.range 78).map (sideStep centerPacked sideOne 56 g0 g1)
end TrialScaleBuilt
theorem sameScaleBuilt : (TrialScaleBuilt.laterTwo, TrialScaleBuilt.laterSide) = (laterTwo, laterSide) := rfl
#print axioms sameScaleBuilt
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
