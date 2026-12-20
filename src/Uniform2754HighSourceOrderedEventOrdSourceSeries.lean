import Uniform2754HighSourceOrderedEventOrdSourceTerm

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def offset (s i : ℕ) := (s * 2^i + 1024) % 2049

def total (d k s c F t : ℕ) :=
  ∑ i ∈ range t, term (d+i) (k+i) (offset s i) c F

def estimate (d k s t : ℕ) (x : ℚ) :=
  ∑ i ∈ range t, physical (d+i) (k+i) (offset s i) x

theorem total_bound {d k t : ℕ} (hd : d+t ≤ 18) (hk : k+t ≤ 11)
    (s a c F h : ℕ) (hf : 0 < F) (he : a*F+c^2 ≤ c*F) :
    estimate d k s t (charge ((a:ℚ)/F) h) ≤
      (total d k s c F t : ℚ) / (1024*F^18) := by
  unfold estimate total
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  exact term_bound (by omega) (by omega) _ _ _ _ _ hf he

#print axioms total_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
