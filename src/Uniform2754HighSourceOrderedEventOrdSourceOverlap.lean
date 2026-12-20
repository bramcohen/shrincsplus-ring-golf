import Uniform2754HighSourceOrderedEventOrdWindowData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
namespace Source

def overlap (n z l : ℕ) :=
  if 2049 ≤ l then n else (min n (z+l)-z) + min n (z+l-2049)

def covers (z l i : ℕ) := (i+2049-z)%2049 < l

theorem covers_iff {n z l i : ℕ} (hn : n ≤ 2049) (hz : z < 2049) (hi : i < n)
    (hl : l < 2049) :
    covers z l i ↔ (z ≤ i ∧ i < min n (z+l)) ∨ i < min n (z+l-2049) := by
  unfold covers
  omega

theorem overlap_card {n z : ℕ} (hn : n ≤ 2049) (hz : z < 2049) (l : ℕ) :
    ((range n).filter (covers z l)).card = overlap n z l := by
  rw [overlap]
  split
  next hl =>
    have hh : ∀ i ∈ range n, covers z l i := fun i _ =>
      (Nat.mod_lt (i+2049-z) (by decide : 0 < 2049)).trans_le hl
    rw [filter_true_of_mem hh,card_range]
  next hl =>
    have he : (range n).filter (covers z l) =
        Ico z (min n (z+l)) ∪ range (min n (z+l-2049)) := by
      ext i
      simp only [mem_filter,mem_range,mem_union,mem_Ico]
      by_cases hi : i < n
      · rw [and_iff_right hi,covers_iff hn hz hi (by omega)]
      omega
    rw [he,card_union_of_disjoint,Nat.card_Ico,card_range]
    exact disjoint_left.mpr (fun _ h1 h2 => by
      rw [mem_Ico] at h1
      rw [mem_range] at h2
      omega)

#print axioms overlap_card
end Source
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
