import Uniform2754HighSourceOrderedEventOrdSourceSeries
import Uniform2754HighSourceOrderedEventOrdSourceMaxima

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def CoversAt (d k t c F D s u : ℕ) : Prop :=
  D ≤ u ∨ total d k s c F t * D ≤ u * (1024*F^18)

theorem ceiling_bound {d k t : ℕ} (hd : d+t ≤ 18) (hk : k+t ≤ 11)
    {a c F D : ℕ} (hf : 0 < F) (hu : 0 < D) (he : a*F+c^2 ≤ c*F)
    {s u : ℕ} (hc : CoversAt d k t c F D s u) (h : ℕ) :
    min 1 (estimate d k s t (charge ((a:ℚ)/F) h)) ≤ (u:ℚ)/D := by
  rcases hc with hc|hc
  · apply min_le_of_left_le
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hc
  apply min_le_of_right_le
  apply (total_bound hd hk s a c F h hf he).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc

theorem schedule_bound {d k t : ℕ} (hd : d+t ≤ 18) (hk : k+t ≤ 11)
    {a c F D : ℕ} (hf : 0 < F) (hu : 0 < D) (he : a*F+c^2 ≤ c*F)
    (f : ℕ → ℕ) (hc : ∀ s < 2049, CoversAt d k t c F D s (f s))
    (h b i j : ℕ) (hj : j < 2^b) :
    min 1 (estimate d k ((i+j)%2049) t (charge ((a:ℚ)/F) h)) ≤
      (maximum f b i : ℚ)/D := by
  apply (ceiling_bound hd hk hf hu he (hc _ (Nat.mod_lt (i+j) (by decide))) h).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast maximum_bound f b i j hj

#print axioms schedule_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
