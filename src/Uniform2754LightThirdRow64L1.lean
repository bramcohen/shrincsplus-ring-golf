import Uniform2754LightSquare64Q20
import Uniform2754LightThirdZero
import Uniform2754LightLateBand20
import Uniform2754LightClippedRows

/-! UNTESTED. Stage three at load 20 width 64, layer `l = 1`, as a `ClippedRow`: ten separate column band terms with the exact bound `g < min 10 (21-1-i)`. -/
namespace WarmCore.Intake.Light.Stream
open Uniform2754.LightNumericBill

set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

/-- UNTESTED. Layer 1 of the stage three dot cells on `thirdZero smallSetup64`, inside the bound `l + i + g <= q`. -/
theorem thirdRow64L1 : ClippedRow smallSetup64 3 (thirdZero smallSetup64) 1 := by
  intro i g hi hg hb
  have hq : smallSetup64.q = 20 := by decide +kernel
  interval_cases i
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 0 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 1 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 2 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 3 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 4 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 5 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 6 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 7 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 8 10 (by decide +kernel) (by decide +kernel) g (by omega)
  · exact ageDot_of_split smallSetup64 3 (thirdZero smallSetup64) 1 9 10 (by decide +kernel) (by decide +kernel) g (by omega)

#print axioms thirdRow64L1
end WarmCore.Intake.Light.Stream
