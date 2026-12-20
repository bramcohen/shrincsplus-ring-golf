import Uniform2754HighSourceOrderedEventOrdSourceJournal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem journal_paid (k : Fin 3) (r s : Ticket) (f : Value) (n : ℕ)
    (t : ℕ) (x : Res) (ds : List (Fin 4)) (hl : ds.length ≤ 9)
    (ho : ¬onS k r s t) (hr : resolves k r s t) :
    journal k r s f n (t+1) x ds = f x n := by
  have hg := resolve_gap k r s t ho hr
  apply quiet_journal _ _ _ _ _ _ _ _ (gap_off k r s hg (by split <;> omega))
  intro u hu hv
  have h := gap_for k r s hg (u-(t+1))
  rw [Nat.add_sub_of_le hu] at h
  exact ⟨gap_miss k r s h (by split <;> omega),
    gap_off k r s (gap_step k r s h) (by split <;> omega)⟩

#print axioms journal_paid
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
