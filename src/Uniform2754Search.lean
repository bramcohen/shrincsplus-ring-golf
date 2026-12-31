import Uniform2754Owner
import Uniform2754Shortage
import Alias29SearchCost
import Alt131
import Alias29Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Uniform2754.Owner
open Finset BigOperators ShrincsGolfCandidate.Match Alias29.SearchCost
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 100000
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
 [Nonempty V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
 (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
 (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) =
     ((2^24 / 131 * 3175861515109864899717998550155069 : ℕ) : ℝ) / Tt)
def branch (b n : ℕ) (s : Shp) := Shp.join b n s s
def shape4 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 8 1183 (ownerShape 4))))
include hx bal in
def shape5 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 4 1183 (branch 8 162 (ownerShape 5)))))
include hx bal in
def shape6 := branch 7 722181 (branch 9 9667 (branch 9 2319 (branch 4 1183 (branch 4 162 (branch 8 77 (ownerShape 6))))))
include hx bal in
end
end Uniform2754.Owner
