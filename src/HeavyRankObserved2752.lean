import HeavyRankSlots2752
import HeavyColumnFibre2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

namespace Projection
open Paths Reentry GuardPower.Exchange
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket)
  (f : Fin 11 → Option (Fin 4))
variable (o : ∀ z, Slots k a r z (f z) ≃ ↥(labels k a r z))

def observedRanks (v : Trials (Fin q)) : Slice (Keys k a r f) :=
  fun z i => blockRank z (v (named k a r f o z i))

theorem observed_eq (v : Trials (Fin q)) :
    observedRanks k a r f o v =
      selectRanks (named k a r f o) (drawAll k (Unit ⊕ Fin q) v).2.1 := rfl

theorem target_rank (v : Trials (Fin q)) (z : Fin 11) :
    observedRanks k a r f o v z (.inl ()) = blockRank z (v (.inl ())) := rfl

theorem helper_rank (v : Trials (Fin q)) (z : Fin 11) (i : Slots k a r z (f z)) :
    observedRanks k a r f o v z (.inr i) = blockRank z (v (.inr (o z i).val)) := rfl

open PhysicalRanks GuardPower
variable {n c : ℕ} (d : Fin n → ↥shifts) (e : ListKey (Fin q) c n)

theorem projected_fibre {A Y D U} {v : Trials (Fin q)}
    (hv : v ∈ GuardPower.Exchange.fibre k d e A Y D U) :
    observedRanks k a r f o v = selectRanks (named k a r f o) Y :=
  (observed_eq k a r f o v).trans
    (congrArg (selectRanks (named k a r f o)) (mem_filter.mp hv).2.2.1)

end Projection

#print axioms Projection.observed_eq
#print axioms Projection.target_rank
#print axioms Projection.helper_rank
#print axioms Projection.projected_fibre
end Meeting
end
end Uniform2752.Heavy.Middle
