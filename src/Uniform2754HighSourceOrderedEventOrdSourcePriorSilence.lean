import Uniform2754HighSourceOrderedEventOrdSourceOffsite
import Uniform2754HighSourceOrderedEventOrdActualLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem silence (k : Fin 3) (r s : Ticket) (a t : ℕ)
    (ho : ¬onS k r s a)
    (h : ∀ i, a ≤ i → i < t → ∀ b, ¬offEvent k r i b s) :
    quiet k r a t s ∧ (a ≤ t → ¬onS k r s t) := by
  have hf : ∀ i, a ≤ i → i ≤ t → ¬onS k r s i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => ho
    | succ i hi ih =>
      intro hh he
      exact h i hi hh true ⟨ih (by omega),he⟩
  exact ⟨fun i hi hu =>
    ⟨fun he => h i hi hu false ⟨hf i hi hu.le,he⟩,hf (i+1) (by omega) hu⟩,
    fun ht => hf t ht le_rfl⟩

#print axioms silence
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
