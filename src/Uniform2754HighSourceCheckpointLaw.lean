import Uniform2754HighSourceCheckpoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
open Contacts Batch Finset Deck
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {n : ℕ} (k : Fin 3) {a b : Bucket n} {x y : Ticket} (i : ℕ)

theorem digit {z w : Ticket} (h : known 36 9 z w) (d : ℕ) (hd : d<36) :
    Event.digits z d=Event.digits w d := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have e : (Paths.splitRanks z.2).1 ⟨d/4,u⟩=(Paths.splitRanks w.2).1 ⟨d/4,u⟩ :=
      h.2.2 ⟨d/4,u⟩ (show d/4<9 by omega)
    rw [e]
  rfl

theorem sameAdvance (h : ∀ f, known 36 9 (a f) (b f)) (g : known 36 9 x y)
    (t : ℕ) (ht : t<36) (Q : Finset Site) :
    advance (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) t Q =
    advance (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) t Q := by
  have e : ∀ f, Sibling (Event.path k (a f)) t=Sibling (Event.path k (b f)) t :=
    fun f => knownSibling k (h f) t ht
  have v : ∀ z, Visited (Event.tapes k a) (t+1) z=Visited (Event.tapes k b) (t+1) z := by
    intro z
    change (∃ f, (Event.path k (a f)).site (t+1)=z)=(∃ f, (Event.path k (b f)).site (t+1)=z)
    simp only [fun f => knownSite k (h f) (t+1) ht]
  have s : ∀ z, Sent (Event.tapes k a) t z=Sent (Event.tapes k b) t z := by
    intro z
    change (∃ f, Sibling (Event.path k (a f)) t=z)=(∃ f, Sibling (Event.path k (b f)) t=z)
    simp only [e]
  have r : GoodSend (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) t =
      GoodSend (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) t := by
    change (∃ f, Sibling (Event.path k (a f)) t=Sibling (Event.path k x) t ∧
      Event.digits x t≤Event.digits (a f) t)=(∃ f, Sibling (Event.path k (b f)) t=
        Sibling (Event.path k y) t ∧ Event.digits y t≤Event.digits (b f) t)
    simp only [e,knownSibling k g t ht,digit g t ht,fun f => digit (h f) t ht]
  ext z
  simp only [advance,push,mem_filter,mem_insert,s,v,r,knownSibling k g t ht,knownSite k g (t+1) ht]

theorem determined (h : ∀ f, known 36 9 (a f) (b f)) (g : known 36 9 x y) :
    state k a x i 36=state k b y i 36 := by
  suffices ∀ t, t≤36 → state k a x i t=state k b y i t from this _ le_rfl
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,state,ih (by omega),sameAdvance k h g t ht]
#print axioms determined
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
