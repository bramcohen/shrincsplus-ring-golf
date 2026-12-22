import Uniform2754LightSquare32Q20
import Uniform2754LightThirdZero
import Uniform2754LightLateBand20
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 20 width 32, layer `l = 2`, as a `ClippedRow`: ten separate column band terms with the exact bound `g < min 10 (21-2-i)`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 2 of the stage three dot cells on `thirdZero smallSetup32`, inside the bound `l + i + g <= q`. -/
theorem thirdRow32L2 : ClippedRow smallSetup32 3 (thirdZero smallSetup32) 2 := by
  intro i g hi hg hb
  have hq : smallSetup32.q = 20 := by decide +kernel
  interval_cases i
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 0 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 1 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 2 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 3 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 4 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 5 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 6 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 7 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 8 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup32 3 (thirdZero smallSetup32) 2 9 10 (by decide +kernel) (by decide +kernel) g (by omega)

#print axioms thirdRow32L2
end WarmCore.Intake.Light.Stream
