import Uniform2754HighSourceOrderedEventOrdSourceTerm

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def hitWeight (z l i : ℕ) (x : ℚ) (d : ℕ) :=
  if i ∈ endpoints z l then x^(d+1) else if covers z l i then x^d else 0

theorem endpoint_covers {z l i : ℕ} (hz : z < 2049) (hl : 2 ≤ l)
    (h : i ∈ endpoints z l) : covers z l i := by
  unfold endpoints at h
  split at h
  · simp at h
  rw [mem_insert,mem_singleton] at h
  unfold covers
  omega

theorem sum_hit {n z l : ℕ} (hn : n ≤ 2049) (hz : z < 2049) (hl : 2 ≤ l)
    (x : ℚ) (d : ℕ) :
    ∑ i ∈ range n, hitWeight z l i x d = weight n z l x d := by
  have he : (range n).filter (· ∈ endpoints z l) = (endpoints z l).filter (· < n) := by
    ext i
    simp [and_comm]
  have hs : ∀ i, hitWeight z l i x d =
      (if covers z l i then x^d else 0) +
      (if i ∈ endpoints z l then x^(d+1)-x^d else 0) := by
    intro i
    by_cases h : i ∈ endpoints z l
    · simp [hitWeight,h,endpoint_covers hz hl h]
    simp [hitWeight,h]
  simp only [hs,sum_add_distrib,←sum_filter,he,sum_const,nsmul_eq_mul,
    overlap_card hn hz,edges_card hz hl,weight,Nat.cast_sub (edges_le hn hz hl)]
  ring

theorem physical_avg {z k : ℕ} (hz : z < 2049) (hk : k ≤ 10) (d : ℕ) (x : ℚ) :
    physical d k z x = (∑ i ∈ range (2^k), hitWeight z (2^d+1) i x d) / (2:ℚ)^k := by
  have hn : 2^k ≤ 2049 := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (by decide)
  rw [sum_hit hn hz (Nat.succ_le_succ (show 0 < (2:ℕ)^d by positivity))]
  rfl

#print axioms physical_avg
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
