import Uniform2754HighSourceOrderedEventOrdSourceGateRate
import Uniform2754HighSourceOrderedEventOrdSourceJournalMean

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

/-- All dates in this part of the block are after the pin and enabled.
The comparison starts off the target, without conditioning on misses. -/
theorem live_bound (u : Fin 3) (r : Ticket) (c : Code.Clock) (age z tc G : ℕ)
    (R : Schedule) (hz : ∀ d, (R d).low = 0)
    (hr : ∀ d, (schedule c ⟨age,1024+z,tc,G⟩
      (fun i => targetChild u r c.j (c.g i.val)) d).Encloses (R d))
    {f : Value} (hf : Marker.Good f) (hc : Complementary f)
    (x : Res) (n t : ℕ) (ds : List (Fin 4)) (hd : ds.Nodup)
    (hs : consecutive (4*c.b) t ds) (ht : 4*c.b+4 ≤ 46) (hu : t+ds.length ≤ 46)
    (ho : ∀ s, occupied u r c.j (age,z) s → ¬onS u r s t)
    (hl : ∀ d ∈ ds, live c age d) :
    VisitBound.weight (occupied u r c.j (age,z)) (fun s => journal u r s f n t x ds) ≤
      probability (occupied u r c.j (age,z)) * roll R f ds .active x n := by
  have he : ∀ d : Fin 4, c.tick d.val < 46 := by
    intro d
    unfold Code.Clock.tick
    omega
  refine journal_mean R hz hf hc x n u r _ _ _ (gate u r c age false)
    (gate u r c age true) ds hd hs ?_ ?_ (fun d _ => gate_exposed u r c age z d (he d))
    hu ho ?_
  · exact fun d _ => (gate_rate u r c age z tc G d (he d) false).trans
      (mul_le_mul_of_nonneg_left (hr d).1 (probNN _))
  · exact fun d _ => (gate_rate u r c age z tc G d (he d) true).trans
      (mul_le_mul_of_nonneg_left (hr d).2.1 (probNN _))
  intro s _ d hd' hn
  exact ⟨fun h => ⟨hl d hd',hn,h⟩,fun h => ⟨hl d hd',hn,h⟩⟩

#print axioms live_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
