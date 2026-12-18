import Uniform2754HighSourceHand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
variable (t : Fin 46) (cut : ℕ) (out : Bool)

def bridge (a y z : Ticket) :=
  known t cut y a ∧ Event.turn y t.val= !(Event.turn a t.val) ∧
  (if Event.turn a t.val=out then holds t cut z a else holds t cut y a)

theorem swapLaw (a b : Ticket) :
    bridge t cut out a (couple t cut out (a,b)).1 (couple t cut out (a,b)).2 := by
  have u := future t cut out a b
  refine ⟨preserve t cut out a b,edgeFlip t cut out a b,?_⟩
  split <;> split at u <;> first | exact u.1 | contradiction

theorem liftEvent (A : Ticket → Prop) :
    probability A = probability (fun z : Ticket × Ticket => A z.1) := by
  unfold probability avg
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,Nat.cast_mul]
  have pos : (Fintype.card Ticket : ℚ) ≠ 0 := by positivity
  field_simp

theorem paySwap (A : Ticket → Prop) (B : Ticket × Ticket → Prop)
    (transfer : ∀ a y z, A a → bridge t cut out a y z → B (y,z)) :
    probability A ≤ probability B := by
  have eq : probability B = probability (fun z => B (couple t cut out z)) := by
    unfold probability avg
    rw [←Equiv.sum_comp (couple t cut out)]
  rw [liftEvent,eq]
  exact probMono (fun z h => transfer z.1 _ _ h (swapLaw t cut out z.1 z.2))

theorem keepDigit {a y z : Ticket} (q : bridge t cut out a y z) (j : ℕ) (lt : j/4<cut) :
    Event.digits y j=Event.digits a j := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have w : (splitRanks y.2).1 ⟨j/4,u⟩=(splitRanks a.2).1 ⟨j/4,u⟩ :=
      q.1.2.2 ⟨j/4,u⟩ lt
    rw [w]
  rfl

theorem copyDigit {a y : Ticket} (q : holds t cut y a) (j : ℕ) (le : cut≤j/4) :
    Event.digits y j=Event.digits a j := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have w : (splitRanks y.2).1 ⟨j/4,u⟩=(splitRanks a.2).1 ⟨j/4,u⟩ :=
      q.2.1 ⟨j/4,u⟩ le
    rw [w]
  rfl
#print axioms paySwap
#print axioms copyDigit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
