import Mathlib.Tactic.IntervalCases
import Uniform2754LightFifthPilot20
import Uniform2754LightFifthRow20C1
import Uniform2754LightFifthRow20C2
import Uniform2754LightFifthRow20C3
import Uniform2754LightFifthRow20C4
import Uniform2754LightFifthRow20C5
import Uniform2754LightFifthRow20C6
import Uniform2754LightFifthRow20C7
import Uniform2754LightFifthRow20C8
import Uniform2754LightFifthRow20C9
import Uniform2754LightClippedRows

/-! UNTESTED. The stage 5 first row at load 20 width 16 as a `ClippedRow` at `l = 0`: the pilot column zero and the nine new columns, with no added cell assumptions. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

/-- UNTESTED. Stage 5, layer zero, load 20 width 16. -/
theorem fifthRow20 : ClippedRow smallSetup20 5 (fifthSlots smallSetup20) 0 := by
  apply clippedRow_of_full
  intro i g hi hg
  interval_cases i
  · exact fifthPilot20 g hg
  · exact fifthRow20C1 g hg
  · exact fifthRow20C2 g hg
  · exact fifthRow20C3 g hg
  · exact fifthRow20C4 g hg
  · exact fifthRow20C5 g hg
  · exact fifthRow20C6 g hg
  · exact fifthRow20C7 g hg
  · exact fifthRow20C8 g hg
  · exact fifthRow20C9 g hg

#print axioms fifthRow20
end WarmCore.Intake.Light.Stream
