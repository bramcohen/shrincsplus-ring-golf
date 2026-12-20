import Uniform2754HighSourceOrderedEventOrdBinomialEntry
import Uniform2754HighSourceOrderedEventOrdBinomialCap
import Uniform2754HighSourceOrderedEventOrdRankMixTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)
  (c b : RankRow α) (m n : ℕ)

/-- Only the first 17 convolution entries are needed. All remaining
weight acts on the same continuation as the entry for 16 companions. -/
def kernelPay (F : ℕ → ℚ) : ℚ :=
  let v := convEntry (rowWeight k a p S c m) (rowWeight k a p S b n)
  let total := meanFactor k a p S 1 c ^ m * meanFactor k a p S 1 b ^ n
  (∑ j ∈ range 17, v j * F j) + (total - ∑ j ∈ range 17, v j) * F 16

theorem rowPay_cap (F : ℕ → ℚ) :
    rowPay k a p S (List.replicate m c ++ List.replicate n b)
      (fun j => F (min 16 j)) = kernelPay k a p S c b m n F := by
  unfold rowPay countPay
  rw [cap_sum 16 _ _ F (mean_vanish k a p S _)]
  have h := pair_total k a p S c b m n
  dsimp only at h
  rw [h,count_entry]
  rfl

theorem kernel_table (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ) :
    meanTable k a p paid fee tail g (List.replicate m c ++ List.replicate n b) =
      ∑ T : Res, kernelPay k a p T c b m n (fun j => tail (min 16 (g+j))) *
        multiplier p paid fee T := by
  unfold meanTable
  apply sum_congr rfl
  intro T _
  rw [←rowPay_cap]
  unfold rowPay countPay
  have he : ∀ j, min 16 (g + min 16 j) = min 16 (g+j) := by intro j; omega
  simp only [he]

#print axioms kernel_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
