import Uniform2754LightRootSmall21
import Uniform2754LightThirdZero
import Uniform2754LightLateBand20
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 21 width 16, layer `l = 3`, as a `ClippedRow`: ten separate column band terms with the exact bound `g < min 10 (22-3-i)`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 3 of the stage three dot cells on `thirdZero smallSetup21`, inside the bound `l + i + g <= q`. -/
theorem thirdRow21L3 : ClippedRow smallSetup21 3 (thirdZero smallSetup21) 3 := by
  intro i g hi hg hb
  have hq : smallSetup21.q = 21 := by decide +kernel
  interval_cases i
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 0 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 1 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 2 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 3 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 4 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 5 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 6 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 7 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 8 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup21 3 (thirdZero smallSetup21) 3 9 10 (by decide +kernel) (by decide +kernel) g (by omega)

#print axioms thirdRow21L3
end WarmCore.Intake.Light.Stream
