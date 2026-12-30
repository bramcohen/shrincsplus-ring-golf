import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleMixed
import Uniform2754RimArithmeticScaleTwo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace TrialScaleDuo
open GuardPack Pool
def twoGuardValues : List ℤ := eval% (List.range 77).map (fun c => eval twoWeights (fun a => (a:ℤ)^c) * 1020^(78-c-2))
def sideGuardValues : List ℤ := eval% (List.range 78).map (fun c => eval sideWeights (fun a => (a:ℤ)^c) * 1020^(78-c-1))
end TrialScaleDuo
theorem sameScaleDuo : (TrialScaleDuo.twoGuardValues, TrialScaleDuo.sideGuardValues) = (twoGuardValues, sideGuardValues) := rfl
#print axioms sameScaleDuo
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
