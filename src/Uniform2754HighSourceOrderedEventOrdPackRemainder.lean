import Uniform2754HighSourceOrderedEventOrdPackMerge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable {α : Type} [Fintype α] (K : α → Quad) (m n B : ℕ)

theorem remainder_le (hs : 15 ≤ m+n) (hB : merged K m n 1 < B) :
    ∑ j ∈ range 16, packedBin K m n B j ≤ merged K m n 1 := by
  unfold merged at hB
  conv_rhs => unfold merged; rw [combined_eq]; simp only [vector,one_pow,mul_one]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (show 16 ≤ m+n+1 by omega)))
  apply le_of_eq
  apply sum_congr rfl
  intro j hj
  unfold packedBin merged
  exact combined_read _ _ _ _ _ _ _ hB j (by have := mem_range.mp hj; omega)

def rawBin (j : ℕ) :=
  if j < 16 then packedBin K m n B j
  else merged K m n 1 - ∑ i ∈ range 16, packedBin K m n B i

theorem rawBin_last (hs : 15 ≤ m+n) (hB : merged K m n 1 < B) :
    (rawBin K m n B 16 : ℚ) =
      (merged K m n 1 : ℚ) - ∑ i ∈ range 16, (packedBin K m n B i : ℚ) := by
  rw [rawBin,if_neg (by decide),Nat.cast_sub (remainder_le K m n B hs hB),Nat.cast_sum]

#print axioms rawBin_last
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
