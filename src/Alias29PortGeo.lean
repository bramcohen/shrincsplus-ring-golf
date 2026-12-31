import Alias29PortCostSound
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp
def tries {ι V : Type*} (A : V → Bool) (f : ι → V) : List ι → ℕ
 | [] => 0
 | i :: I => if A (f i) then 1 else tries A f I + 1
section
variable {V ι : Type} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]
end
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (A : V → Bool)
end
end ShrincsGolfCandidate.Match
