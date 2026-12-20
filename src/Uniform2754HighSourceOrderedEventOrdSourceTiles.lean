import Uniform2754HighSourceOrderedEventOrdSourceGrid
import Uniform2754HighSourceOrderedEventOrdPackCensus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem tile_word {d k t start words n : ℕ}
    (h : Code.mismatch d k t start words n = 0) {i : ℕ} (hi : i < n) :
    Code.word d k t (start+i) = Code.field words 304 i := by
  rw [Code.mismatch,Raw.acc_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  have he := h i (mem_range.mpr hi)
  by_contra hn
  simp [hn] at he

theorem tile_valid {w charges prices n : ℕ}
    (h : Code.failures w charges prices n = 0) {i : ℕ} (hi : i < n) :
    Code.valid w (Code.field charges 96 i) (Code.field prices 49 i) = true := by
  rw [Code.failures,Raw.acc_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  have he := h i (mem_range.mpr hi)
  by_contra hn
  simp [hn] at he

#print axioms tile_word
#print axioms tile_valid
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
