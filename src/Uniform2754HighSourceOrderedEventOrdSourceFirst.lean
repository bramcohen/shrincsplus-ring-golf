import Uniform2754HighSourceOrderedEventOrdSourceSeparate
import Uniform2754HighSourceOrderedEventOrdSourceMarginal
import Uniform2754HighSourceOrderedEventOrdSourceEscortBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

/-- The events on different dates need not be independent. The caller
supplies a pointwise bound and an exposure time for each arrival. -/
theorem first_contact (R : Schedule) (hz : ∀ d, (R d).low = 0)
    {f : Value} (hf : Marker.Good f) (hc : Complementary f)
    (x : Res) (n : ℕ) (k : Fin 3) (r : Ticket) (a : ℕ)
    (H : Ticket → Prop) (P A : Fin 4 → Ticket → Prop)
    (ds : List (Fin 4)) (hd : ds.Nodup)
    (hp : ∀ d ∈ ds, probability (fun s => H s ∧ P d s) ≤ probability H * (R d).resolve)
    (ha : ∀ d ∈ ds, probability (fun s => H s ∧ A d s) ≤ probability H * (R d).arrive)
    (he : ∀ d ∈ ds, Exposed k (a+d.val+1) (fun s => H s ∧ A d s))
    (ht : ∀ d : Fin 4, ∀ ts, d :: ts <:+ ds → a+d.val+1+ts.length ≤ 46)
    (G : Ticket → ℚ)
    (hg : ∀ s, H s → G s ≤ f x n + impact f x n P A
      (fun d ts y => escort r f n y (a+d.val+1) x ts) s ds) :
    weight H G ≤ probability H * roll R f ds .active x n := by
  let C := fun (d : Fin 4) ts y => escort r f n y (a+d.val+1) x ts
  have hle : weight H G ≤ weight H (fun s => f x n + impact f x n P A C s ds) := by
    apply avgMono
    intro s
    by_cases h : H s
    · simpa only [if_pos h] using hg s h
    simp [h]
  apply hle.trans
  rw [weight_add,weight_const]
  apply le_trans _ (mul_le_mul_of_nonneg_left (separate R hz hf hc n ds hd x) (probNN H))
  rw [mul_add]
  apply add_le_add le_rfl
  apply marginal R hf x n H P A C ds hp ha
  intro d ts hs
  exact escort_bound R k r hf n _ x ts (ht d ts hs) _ (he d (hs.subset (by simp)))

#print axioms first_contact
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
