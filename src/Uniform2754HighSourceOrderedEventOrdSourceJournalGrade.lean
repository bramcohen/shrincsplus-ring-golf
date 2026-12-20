import Uniform2754HighSourceOrderedEventOrdSourceJournalPaid
import Uniform2754HighSourceOrderedEventOrdSourceJournalHere
import Uniform2754HighSourceOrderedEventOrdSourceJoinLog
import Uniform2754HighSourceOrderedEventOrdSourceEscortBound
import Uniform2754HighSourceOrderedEventOrdSourcePadDays

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem journal_resolve (k : Fin 3) (r : Ticket) (K : Ticket → Prop)
    (R : Schedule) (hz : ∀ d, (R d).low = 0) {f : Value} (hf : Marker.Good f)
    (t : ℕ) (d : Fin 4) (ds : List (Fin 4)) (hl : ds.length ≤ 9) (x : Res) (n : ℕ)
    (ho : ∀ s, K s → ¬onS k r s t) :
    weight (fun s => K s ∧ resolves k r s t) (fun s => journal k r s f n t x (d::ds)) ≤
      probability (fun s => K s ∧ resolves k r s t) * roll R f ds .active (paid d x) n := by
  rw [←weight_const]
  apply avgMono
  intro s
  by_cases h : K s ∧ resolves k r s t
  · rw [if_pos h,if_pos h]
    dsimp only
    rw [journal,if_pos (Or.inr h.2),
      journal_paid k r s f n t _ ds hl (ho s h.1) h.2]
    exact pad_dates R hz hf (ds := []) (ts := ds) (by exact ⟨ds,by simp⟩) _ _
  simp [h]

theorem journal_join (k : Fin 3) (r : Ticket) (H K : Ticket → Prop)
    (R : Schedule) {f : Value} (hf : Marker.Good f)
    (t : ℕ) (d : Fin 4) (ds : List (Fin 4)) (hl : ds.length ≤ 9) (x : Res) (n : ℕ)
    (ht : t+1+ds.length ≤ 46) (hk : logEvent k r H K t)
    (he : Exposed k t H) (ho : ∀ s, K s → ¬onS k r s t) :
    weight (joining k r K t) (fun s => journal k r s f n t x (d::ds)) ≤
      probability (joining k r K t) * roll R f ds .companion x n := by
  apply le_trans _ (escort_bound R k r hf n _ x ds ht _ (join_exposed k r H K hk he (by omega)))
  apply avgMono
  intro s
  by_cases h : joining k r K t s
  · rw [if_pos h,if_pos h]
    dsimp only
    rw [journal,if_neg (not_or.mpr ⟨ho s h.1.1,h.1.2⟩),
      journal_here k r s f n _ _ ds (by omega) h.2]
  simp [h]

#print axioms journal_resolve
#print axioms journal_join
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
