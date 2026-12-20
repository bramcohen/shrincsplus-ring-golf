import Uniform2754HighSourceOrderedEventOrdPositiveReset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (r s : ℕ)

/-- On a high enough digit either turn at the resolving parent suffices.
Otherwise a resolution fixes the turn, delaying exposure by one date. -/
def resolved (y : Ticket) : Prop :=
  H y ∧ resolves k x y r ∧ s = if Event.digits x r ≤ Event.digits y r then r else r+1

theorem both_turns (y : Ticket) (hd : Event.digits x r ≤ Event.digits y r)
    (hp : step ((Event.path k y).site r) (Event.turn x r) = Sibling (Event.path k x) r) :
    resolves k x y r := by
  by_cases he : Event.turn y r = Event.turn x r
  · left
    rwa [site_succ,he]
  right
  refine ⟨?_,hd⟩
  have hn : (!(Event.turn y r)) = Event.turn x r := by
    cases a : Event.turn y r <;> cases b : Event.turn x r <;> simp_all
  rwa [sib_eq k y,hn]

theorem resolved_exposed (hx : Exposed k r H) (ho : ∀ y, H y → ¬onS k x y r)
    (ht : r < 46) : Exposed k s (resolved k x H r s) := by
  rintro a ha n y b ⟨hy,hr,hs⟩
  have hle : r ≤ a := by split at hs <;> omega
  refine ⟨hx a hle n y b hy,?_,by rw [digits_replace]; exact hs⟩
  split at hs
  next hd =>
    apply both_turns k x r
    · rwa [digits_replace]
    rw [Wide.start k y a b hle ht.le]
    exact resolve_parent k x y r (ho y hy) hr
  exact (resolves_replace k x y a b r (by omega) ht).mpr hr

#print axioms resolved_exposed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
