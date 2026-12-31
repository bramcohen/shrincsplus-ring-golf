import Uniform2754DrawPLayout
import Uniform2754CallsSharp
namespace Uniform2754.Calls.DigestP
open Alias29 (rawMass)
open Alias29.U2754.DigestP (Answer Accepted Choice Place Route Ranks good limbs layout Point)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2500
set_option exponentiation.threshold 600
abbrev Mark (P : Point) := (s : Place) → Alias29.U2754.MapP.Label P.h (s.2.1,s.2.2.2) →
 Route → Ranks → Fin 16773 → Fin P.T
variable (P : Point) (mark : Mark P)
def acceptance (P : Point) : ℚ :=
 (2^Alt131.RAW * Alt131.base * 255^12 * (Alt131.Q2 * P.K) : Nat) / 2^256
theorem const_fact : 2^Alt131.RAW * Alt131.base * 255^12 * Alt131.Q2 =
 Alt131.Z * (64 * 2^46 * 255^15 * 16773) := by decide +kernel
theorem Z_pos : 0 < Alt131.Z := by decide +kernel
end
end Uniform2754.Calls.DigestP
