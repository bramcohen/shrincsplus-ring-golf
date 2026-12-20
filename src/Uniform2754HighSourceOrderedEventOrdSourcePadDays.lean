import Uniform2754HighSourceOrderedEventOrdMarkerGood

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem add_date (R : Schedule) (hz : ∀ d, (R d).low = 0)
    {f : Value} (hf : Marker.Good f) (d : Fin 4) (ds : List (Fin 4)) :
    roll R f ds .active ≤ roll R f (d :: ds) .active := by
  intro x n
  have h := roll_good R hf ds
  have he : ∀ y : ℚ, y = (R d).active y y 0 := by
    intro y
    unfold Rate.active
    rw [hz]
    ring
  rw [roll,tick]
  exact (he _).trans_le ((R d).active_mono le_rfl
    ((h _).mono (pay_le d x) n) ((h _).nn x n))

theorem pad_dates (R : Schedule) (hz : ∀ d, (R d).low = 0)
    {f : Value} (hf : Marker.Good f) {ds ts : List (Fin 4)} (h : ds <:+ ts) :
    roll R f ds .active ≤ roll R f ts .active := by
  obtain ⟨l,rfl⟩ := h
  induction l with
  | nil => exact le_rfl
  | cons d l ih => exact ih.trans (add_date R hz hf d (l ++ ds))

#print axioms pad_dates
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
