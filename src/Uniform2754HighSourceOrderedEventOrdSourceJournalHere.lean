import Uniform2754HighSourceOrderedEventOrdSourceJournal
import Uniform2754HighSourceOrderedEventOrdSourceEscort

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem journal_here (k : Fin 3) (r s : Ticket) (f : Value) (n : ℕ)
    (t : ℕ) (x : Res) (ds : List (Fin 4)) (hl : ds.length ≤ 10)
    (ho : onS k r s t) :
    journal k r s f n t x ds = escort r f n s t x ds := by
  induction ds generalizing t x with
  | nil => simp [journal,escort,ho]
  | cons d ds ih =>
    rw [List.length_cons] at hl
    rw [journal,if_pos (Or.inl ho),escort]
    by_cases he : Event.turn s t = Event.turn r t
    · have hh := geo_follow k r s t ho he
      rw [if_pos he,if_neg (by simp [he]),add_zero]
      exact ih _ _ (by omega) hh
    have hn : Event.turn s t = !(Event.turn r t) := by
      revert he
      cases Event.turn s t <;> cases Event.turn r t <;> decide
    have ha : ¬onS k r s (t+1) := (geo_diverge k r s t ho hn).2
    rw [if_neg he,if_pos hn,zero_add]
    exact quiet_journal k r s f n _ _ ds ha
      (fun u hu hv => departed_inertRA k r ho ha u hu (by omega))

#print axioms journal_here
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
