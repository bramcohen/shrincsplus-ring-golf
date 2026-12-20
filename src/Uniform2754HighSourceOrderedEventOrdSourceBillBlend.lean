import Uniform2754HighSourceOrderedEventOrdSourceSafeBlend
import Uniform2754HighSourceOrderedEventOrdSourceRetainFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem amount_complementary (k : Fin 3) (b : Fin 11) (p : Phase)
    (fee : Fin 4 → ℚ) (q m c : ℕ) (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    {v : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) :
    Complementary (Marker.amount k b p fee q m c v) := by
  by_cases h : 16 ≤ c
  · have he : Marker.amount k b p fee q m c v =
        fun x => targetValue k b none q 0 fee v (safe p x) := by
      funext x n
      have hs : safe none (safe p x) = safe p x := by funext i; simp [safe]
      simp [Marker.amount,Plan.price,h,targetValue,hs]
    rw [he]
    exact (target_complementary k b none q 0 fee hf v hn).safe_mask p
  let t := freeSlots p q m c
  let a := Plan.factor ⟨p,(fun _ => false),fee,0,v,q⟩ t
  have ha : 0 ≤ a := by
    unfold a Plan.factor
    cases p <;> positivity
  have he : Marker.amount k b p fee q m c v =
      fun x n => a * targetValue k b p c (t-c) fee v x n := by
    funext x n
    simp [Marker.amount,Plan.price,h,targetValue,a,Plan.factor,t]
  rw [he]
  exact (target_complementary k b p c (t-c) fee hf v hn).scale ha

#print axioms amount_complementary
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
