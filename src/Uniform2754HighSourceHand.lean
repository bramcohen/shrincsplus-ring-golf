import Uniform2754HighSourceDeck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
variable (t : Fin 46) (cut : ℕ) (out : Bool) (a b : Ticket)
theorem outward (e : Event.turn a t.val=out) :
    deal (couple t cut out (a,b)).1 = complement t (append t cut (deal a) (deal b)) ∧
    deal (couple t cut out (a,b)).2 = append t cut (deal b) (deal a) := by
  have q := coupledData t cut out a b
  change (deal a).2.1 t=out at e
  change _ = (complement t (exchange t cut out (deal a,deal b)).1,
    (exchange t cut out (deal a,deal b)).2) at q
  simpa only [exchange,e,if_true,Prod.mk.injEq] using q

theorem inward (e : Event.turn a t.val≠out) :
    deal (couple t cut out (a,b)).1 = complement t (deal a) ∧
    deal (couple t cut out (a,b)).2 = deal b := by
  have q := coupledData t cut out a b
  change (deal a).2.1 t≠out at e
  change _ = (complement t (exchange t cut out (deal a,deal b)).1,
    (exchange t cut out (deal a,deal b)).2) at q
  simpa only [exchange,e,if_false,Prod.mk.injEq] using q

def known (t : Fin 46) (cut : ℕ) (a b : Ticket) :=
  (deal a).1=(deal b).1 ∧
  (∀ j : Fin 46, j<t → (deal a).2.1 j=(deal b).2.1 j) ∧
  (∀ j : Fin 11, j.val<cut → (deal a).2.2.1 j=(deal b).2.2.1 j)

theorem preserve : known t cut (couple t cut out (a,b)).1 a := by
  unfold known
  by_cases e : Event.turn a t.val=out
  · rw [(outward t cut out a b e).1]
    exact ⟨rfl,fun j h => by simp [complement,append,h.ne,not_lt_of_ge h.le],
      fun j h => by simp [complement,append,not_le_of_gt h]⟩
  rw [(inward t cut out a b e).1]
  exact ⟨rfl,fun j h => by simp [complement,h.ne],fun _ _ => rfl⟩

theorem edgeFlip : Event.turn (couple t cut out (a,b)).1 t.val= !(Event.turn a t.val) := by
  change (deal _).2.1 t= !(Event.turn a t.val)
  by_cases e : Event.turn a t.val=out
  · rw [(outward t cut out a b e).1]
    simp only [complement,append,lt_self_iff_false,if_false,if_true]
    rfl
  rw [(inward t cut out a b e).1]
  exact if_pos rfl

def holds (t : Fin 46) (cut : ℕ) (a b : Ticket) :=
  (∀ j : Fin 46, t<j → (deal a).2.1 j=(deal b).2.1 j) ∧
  (∀ j : Fin 11, cut≤j.val → (deal a).2.2.1 j=(deal b).2.2.1 j) ∧
  (deal a).2.2.2=(deal b).2.2.2

theorem future :
    if Event.turn a t.val=out then
      holds t cut (couple t cut out (a,b)).2 a ∧ holds t cut (couple t cut out (a,b)).1 b
    else holds t cut (couple t cut out (a,b)).1 a ∧ holds t cut (couple t cut out (a,b)).2 b := by
  unfold holds
  split
  next e =>
    obtain ⟨u,v⟩ := outward t cut out a b e
    rw [u,v]
    exact ⟨⟨fun j h => by simp [append,h],fun j h => by simp [append,h],rfl⟩,
      fun j h => by simp [complement,append,h,h.ne'],fun j h => by simp [complement,append,h],rfl⟩
  next e =>
    obtain ⟨u,v⟩ := inward t cut out a b e
    rw [u,v]
    exact ⟨⟨fun j h => by simp [complement,h.ne'],fun _ _ => rfl,rfl⟩,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
#print axioms future
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
