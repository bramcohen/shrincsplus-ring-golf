import Uniform2754HighSourceOrderedEventOrdSourcePremium

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

/-- The zero lower arrival rate lets us charge each possible first
contact separately, keeping the full baseline on the other paths. -/
theorem separate (R : Schedule) (hz : ∀ d, (R d).low = 0)
    {f : Value} (hf : Marker.Good f) (hc : Complementary f)
    (n : ℕ) (ds : List (Fin 4)) (hd : ds.Nodup) (x : Res) :
    f x n + premium R f x n ds ≤ roll R f ds .active x n := by
  induction ds generalizing x with
  | nil => simp [premium,roll]
  | cons d ds ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp hd
    have hpay := (add_le_add (le_refl (f (paid d x) n)) (premium_mono R hf hc x n d ds he)
      ).trans (ih ht (paid d x))
    rw [premium,roll,tick]
    apply le_trans _ ((R d).active_mono (ih ht x) hpay le_rfl)
    unfold Rate.active
    rw [hz]
    exact le_of_eq (by ring)

#print axioms separate
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
