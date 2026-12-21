import Uniform2754IncompleteD1TurnList

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t : ℕ} {k : Fin 3} {P : Ticket → Prop} {H : Conditions n}
variable {K : Finset (Fin n)}
theorem turnListCost (hi : t < 46) (ready : ∀ b ∈ K, Exposed k t (H b))
    (parent : Exposed k t P) (p : Option (WaitingPair n)) (pair : readyPair k t H K p)
    (price : Price) (r : Row) (f : State → ℚ) (s : State) (m : Marks) (a : ℕ)
    (status : s.pending = p.isSome) (S : Finset (Fin n)) :
    ((turnList S p).map fun z => z.cost p P H K price r t f s m a).sum =
      weight P (thinLanes H K S t false) * remaining price r t f s m a := by
  cases p with
  | none =>
    rw [soloList]
    simp only [TurnCase.cost,TurnCase.lanes,TurnCase.mode,TurnCase.fee,one_mul]
    exact soloBudget (S:=S) price r f s m a hi ready parent status
  | some w =>
    obtain ⟨ne,l,h,off,out⟩ := pair w rfl
    rw [pairList]
    exact pendingBudget (S:=S) price r f s m a hi ready parent ne l h off out status w.prior

#print axioms turnListCost
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
