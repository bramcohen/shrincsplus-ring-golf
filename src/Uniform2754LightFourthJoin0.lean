import Mathlib.Tactic.IntervalCases
import Uniform2754LightFourthPilot20
import Uniform2754LightFourthRow20C1
import Uniform2754LightFourthRow20C2
import Uniform2754LightFourthRow20C3
import Uniform2754LightFourthRow20C4
import Uniform2754LightFourthRow20C5
import Uniform2754LightFourthRow20C6
import Uniform2754LightFourthRow20C7
import Uniform2754LightFourthRow20C8
import Uniform2754LightFourthRow20C9
import Uniform2754LightClippedRows

/-! UNTESTED. The stage 4 first row at load 20 width 16 as a `ClippedRow` at `l = 0`: the pilot column zero and the nine new columns, with no added cell assumptions. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Stage 4, layer zero, load 20 width 16. -/
theorem fourthRow20 : ClippedRow smallSetup20 4 (fourthSlots smallSetup20) 0 := by
  apply clippedRow_of_full
  intro i g hi hg
  interval_cases i
  · exact fourthPilot20 g hg
  · exact fourthRow20C1 g hg
  · exact fourthRow20C2 g hg
  · exact fourthRow20C3 g hg
  · exact fourthRow20C4 g hg
  · exact fourthRow20C5 g hg
  · exact fourthRow20C6 g hg
  · exact fourthRow20C7 g hg
  · exact fourthRow20C8 g hg
  · exact fourthRow20C9 g hg

#print axioms fourthRow20
end WarmCore.Intake.Light.Stream
