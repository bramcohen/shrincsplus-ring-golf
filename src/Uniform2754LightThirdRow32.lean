import Mathlib.Tactic.IntervalCases
import Uniform2754LightSquare32Q20
import Uniform2754LightThirdZero
import Uniform2754LightLateBand20

/-! UNTESTED. One bounded row pilot of the stage three guard at load 20, width 32: the dot cells at `l = 0` on `thirdZero smallSetup32`, the
ten columns each by its own lower band and upper band proofs through `ageDot_of_split`. -/
namespace WarmCore.Intake.Light.Stream

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Row `l = 0`, columns `i < 10`, all ten `g`, of `ageDot` at stage three on `thirdZero smallSetup32`. -/
theorem thirdRow32 (i : Nat) (hi : i < 10) (g : Nat) (hg : g < 10) :
    ageDot smallSetup32 3 (thirdZero smallSetup32) 0 i g = true := by
  interval_cases i
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 0 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 1 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 2 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 3 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 4 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 5 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 6 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 7 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 8 10 (by decide +kernel) (by decide +kernel) g hg
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 0 9 10 (by decide +kernel) (by decide +kernel) g hg

#print axioms thirdRow32
end WarmCore.Intake.Light.Stream
