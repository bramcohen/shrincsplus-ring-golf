import HeavyMarkerReference2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target.Owners
variable {q : ℕ} {k : Fin 3} {j : ℕ} {l : Timeline} {f : Setting}

namespace Reference
variable (h : Reference q k j l f) (z : Fin 11) (p : Orders l f)

theorem injective : Function.Injective h.listing.names := by
  intro u v e
  funext w
  apply Equiv.ext
  intro i
  apply (h.arriving w).injective
  apply Subtype.ext
  exact congrArg (fun m : Lane (l w) (f w) ↪ Fin q => m (.inr (.inl i))) (congrFun e w)

theorem forced_name (i : Fin q) (hi : i ∈ h.forced z) :
    ∃ a, h.listing.names p z (.inr (.inr a)) = i := by
  obtain ⟨a,ha⟩ := (h.marked z).surjective ⟨i,hi⟩
  exact ⟨a,congrArg Subtype.val ha⟩

include h in
theorem valid_entry (v : Data) : valid v k z (l z) (f z) := by
  have a := Meeting.entry_legal k h.a h.r z j h.ok v (h.legal z)
  simpa only [h.route,valid] using a

theorem start_ok (v : Data) (u : Lane (l z) (f z)) :
    h.listing.start p z u ∈ starts (inputs v k z) (l z).fromState.1.val (l z).count.val (f z) u := by
  rcases u with i|(i|i)
  · exact mem_singleton.mpr ((Meeting.zero_iff k h.a h.r z (h.order z p (.inl i))).mpr
      (h.entering z i).property)
  · exact Meeting.ordinary_start k h.a h.r z (h.order z p (.inr (.inl i)))
      (mem_sdiff.mp (h.arriving z (p z i)).property).1
  exact mem_singleton.mpr ((Meeting.enter_iff k h.a h.r z
    (h.order z p (.inr (.inr i))) ((f z).getD 0)).mpr
    ((h.legal z).at_turn _ (h.marked z i).property))

theorem first (u : Lane (l z) (f z)) :
    Meeting.first (Event.tapes k h.a) (Event.path k h.r) (h.listing.names p z u)
      (4*z.val) (h.listing.start p z u) :=
  Meeting.start_first _ _ _ (h.order z p u)

end Reference

end MarkerTerms

#print axioms MarkerTerms.Reference.injective
#print axioms MarkerTerms.Reference.forced_name
#print axioms MarkerTerms.Reference.valid_entry
#print axioms MarkerTerms.Reference.start_ok
#print axioms MarkerTerms.Reference.first
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
