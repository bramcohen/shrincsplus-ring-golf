import Uniform2754HighSourceOrderedEventOrdSourceOverlap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def edges (n z l : ℕ) :=
  if 2049 ≤ l then 0 else (if z < n then 1 else 0) +
    (if (z+l-1)%2049 < n then 1 else 0)

def endpoints (z l : ℕ) : Finset ℕ :=
  if 2049 ≤ l then ∅ else {z,(z+l-1)%2049}

theorem edges_card {z l : ℕ} (hz : z < 2049) (hl : 2 ≤ l) (n : ℕ) :
    ((endpoints z l).filter (· < n)).card = edges n z l := by
  unfold endpoints edges
  split
  · simp
  have hd : z ≠ (z+l-1)%2049 := by omega
  rw [show ({(z+l-1)%2049} : Finset ℕ) = insert ((z+l-1)%2049) ∅ by rfl,
    filter_insert,filter_insert]
  by_cases ha : z < n <;> by_cases hb : (z+l-1)%2049 < n <;>
    simp [ha,hb,hd]

theorem edges_le {n z l : ℕ} (hn : n ≤ 2049) (hz : z < 2049) (hl : 2 ≤ l) :
    edges n z l ≤ overlap n z l := by
  rw [←edges_card hz hl,←overlap_card hn hz]
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_range] at hi ⊢
  refine ⟨hi.2,?_⟩
  have h := hi.1
  unfold endpoints at h
  split at h
  · simp at h
  rw [mem_insert,mem_singleton] at h
  unfold covers
  omega

#print axioms edges_le
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
