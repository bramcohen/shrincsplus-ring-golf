import Refresh2752
import Uniform2752LoopTape
namespace Uniform2752.Refresh
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] message seed index stream pool
abbrev Env (D : Finset Query) (N : ℕ) := Sample D (BitVec 256) N
abbrev Fresh (D : Finset Query) := Draw D (BitVec 256)
variable {D : Finset Query} {s : MachineState} {N n : ℕ}
def prefixHash (s : MachineState) (n : ℕ) (x : Env D N) : Hash := fun q =>
 if hi : ∃ i : Fin N, i.val < N - n ∧ q = index s (extend D ∅ x.1) i.val then
  x.2 hi.choose
 else hide s (extend D ∅ x.1) q
variable {x y : Env D N} {locked : Set D}
def Kept (locked : Set D) (q : Query) := ∀ hq : q ∈ D, (⟨q,hq⟩ : D) ∈ locked
end
end Uniform2752.Refresh
