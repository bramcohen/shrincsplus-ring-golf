import Alias29PortAll
import Uniform2754CallsSearch
namespace Uniform2754.Calls
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
variable {N V : Type} [DecidableEq N] [Fintype V] [DecidableEq V] [Nonempty V]
 (π : V → N) (atom : ∀ y, (#{v | π v = y} : ℝ) ≤ (1/2^126) * Fintype.card V)
include atom in
def halves : Width → ℕ
 | .w16 => 25 | .w32 => 17 | .w64 => 15
variable [Fintype N] (res : ∀ b, N → Fin (2^b))
 (bal : ∀ b ≤ 9, Bal fun v => res b (π v)) {w : Width}
include atom bal in
include atom bal in
end
end Uniform2754.Calls
