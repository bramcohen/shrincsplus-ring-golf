import Uniform2754LightSquare32Q20
import Uniform2754LightThirdZero
import Uniform2754LightLateBand20
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 20 width 32, layer `l = 8`, as a `ClippedRow`: ten separate column band terms with the exact bound `g < min 10 (21-8-i)`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 8 of the stage three dot cells on `thirdZero smallSetup32`, inside the bound `l + i + g <= q`. -/
theorem thirdRow32L8 : ClippedRow smallSetup32 3 (thirdZero smallSetup32) 8 := by
  intro i g hi hg hb
  have hq : smallSetup32.q = 20 := by decide +kernel
  interval_cases i
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 0 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 1 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 2 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 3 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 4 9 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 5 8 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 6 7 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 7 6 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 8 5 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 8 9 4 (by decide +kernel) (by decide +kernel) g (by omega)

#print axioms thirdRow32L8
end WarmCore.Intake.Light.Stream
