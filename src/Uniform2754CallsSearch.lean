import Uniform2754Calls
import Uniform2754Search
namespace Uniform2754.Calls
open Alt131 (mF pL)
open Uniform2754.Signing ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.Match.Shp Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
def shape : Width → Shp
 | .w16 => Owner.shape4 | .w32 => Owner.shape5 | .w64 => Owner.shape6
theorem profile_eq (w : Width) :
  limits w = (Shortage.profile w.owners).map Prod.snd ∧
  (shape w).cap = mF ∧ (limits w).length = w.row + 5 := by
 cases w <;> decide +kernel
variable {N V Ω : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
 [Nonempty V] [Fintype Ω] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
 (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
 (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) =
     ((2^24 / 131 * 3175861515109864899717998550155069 : ℕ) : ℝ) / Alias29.SearchCost.Tt)
include bal hx in
abbrev Tape (N V : Type) (w : Width) :=
 Orc N V (shape w) × (Inp N (shape w) → V)
variable {w : Width}
include bal hx in
end
end Uniform2754.Calls
