import Uniform2754IncompleteD1ModeCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t : ℕ} {k : Fin 3} {P : Ticket → Prop} {H : Conditions n}
variable {K S : Finset (Fin n)} {i o : Fin n}

def thinLanes (H : Conditions n) (K S : Finset (Fin n)) (t : ℕ) (c : Bool) :=
  prescribe H K t (thinBits c S)

theorem thinWeight (hi : t < 46) (ready : ∀ b ∈ K, Exposed k t (H b))
    (P : Ticket → Prop) (S : Finset (Fin n)) (c : Bool) :
    weight P (thinLanes H K S t c) = weight P H * (1/2)^K.card := by
  unfold weight thinLanes
  rw [prescribe_prob H K hi ready,mul_assoc]

theorem thinPairWeight (hi : t < 46) (ready : ∀ b ∈ K, Exposed k t (H b))
    (parent : Exposed k t P) (ne : i ≠ o) (left : Exposed k t (H i)) (right : Exposed k t (H o))
    (outside : i ∉ K) (out : o ∉ K) (c d e : Bool) :
    weight (parentTurn P t c) (pairTurns (thinLanes H K S t c) t i o d e) =
    weight P (thinLanes H K S t false) / 8 := by
  have l : Exposed k t (thinLanes H K S t c i) := by
    rw [thinLanes,prescribe_off _ _ _ outside]
    exact left
  have h : Exposed k t (thinLanes H K S t c o) := by
    rw [thinLanes,prescribe_off _ _ _ out]
    exact right
  rw [pairWeight hi parent ne l h,thinWeight hi ready,thinWeight hi ready]

variable (price : Price) (r : Row) (f : State → ℚ) (s : State) (m : Marks) (a : ℕ)

theorem pendingBudget (hi : t < 46) (ready : ∀ b ∈ K, Exposed k t (H b))
    (parent : Exposed k t P) (ne : i ≠ o) (left : Exposed k t (H i)) (right : Exposed k t (H o))
    (outside : i ∉ K) (out : o ∉ K) (p : s.pending = true) (b : Bool) :
    (sumBits fun c => sumBits fun d => sumBits fun e =>
      weight (parentTurn P t c) (pairTurns (thinLanes H K S t c) t i o d e) *
        ((PairPrice.charge (rebate r t s) b c d e : ℚ) *
          modeCost price r t f s m a (pairMode b c d))) =
      weight P (thinLanes H K S t false) * remaining price r t f s m a := by
  rw [←pendingCost price r t f s m a p b]
  simp only [sumBits,thinPairWeight hi ready parent ne left right outside out]
  ring

theorem soloBudget (hi : t < 46) (ready : ∀ b ∈ K, Exposed k t (H b))
    (parent : Exposed k t P) (p : s.pending = false) :
    (sumBits fun c => weight (parentTurn P t c) (thinLanes H K S t c) *
        modeCost price r t f s m a 0) =
      weight P (thinLanes H K S t false) * remaining price r t f s m a := by
  simp only [sumBits,thinWeight hi ready,noPairCost price r t f s m a p]
  unfold weight parentTurn
  rw [turnExact parent hi,turnExact parent hi]
  ring

#print axioms pendingBudget
#print axioms soloBudget
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
