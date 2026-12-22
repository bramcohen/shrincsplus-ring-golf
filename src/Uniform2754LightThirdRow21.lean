import Mathlib.Tactic.IntervalCases
import Uniform2754LightRootSmall21
import Uniform2754LightThirdZero
import Uniform2754LightLateBand20

/-! UNTESTED. One bounded row pilot of the stage three guard at load 21, width 16: the dot cells at `l = 0` on `thirdZero smallSetup21`, the
ten columns each by its own lower band and upper band proofs through `ageDot_of_split`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Row `l = 0`, columns `i < 10`, all ten `g`, of `ageDot` at stage three on `thirdZero smallSetup21`. -/
theorem thirdRow21 (i : Nat) (hi : i < 10) (g : Nat) (hg : g < 10) :
    ageDot WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 i g = true := by
  interval_cases i
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 0 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 1 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 2 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 3 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 4 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 5 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 6 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 7 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 8 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split WarmCore.Intake.Light.smallSetup21 3 (thirdZero WarmCore.Intake.Light.smallSetup21) 0 9 10 (by decide +kernel) (by decide +kernel) g hg

#print axioms thirdRow21
end WarmCore.Intake.Light.Stream
