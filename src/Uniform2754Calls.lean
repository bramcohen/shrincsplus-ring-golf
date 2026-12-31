import Uniform2754CallsTrace
import Uniform2754Signing
import Alt131
import Alias29Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Expect
namespace Uniform2754.Calls
open Alt131 (pL)
open Uniform2754.Signing Finset BigOperators
noncomputable section
set_option maxHeartbeats 400000
def Width.row : Width → Nat
 | .w16 => 1 | .w32 => 2 | .w64 => 3
variable {w : Width}
variable {Ω : Type} [Fintype Ω] (visit : Ω → Visit w) (extra : Ω → ℕ)
 (failed : Ω → Bool)
end
end Uniform2754.Calls
