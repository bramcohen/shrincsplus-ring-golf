import Uniform2754HighSourceOrderedEventOrdBinomialConv
import Uniform2754HighSourceOrderedEventOrdBinomialSelect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

theorem rowWeight_zero (r : RankRow α) (m j : ℕ) (h : m < j) :
    rowWeight k a p S r m j = 0 := by
  simp [rowWeight,binWeight,Nat.choose_eq_zero_of_lt h]

theorem count_entry (c b : RankRow α) (m n : ℕ) :
    meanCounts k a p S (List.replicate m c ++ List.replicate n b) =
      convEntry (rowWeight k a p S c m) (rowWeight k a p S b n) := by
  funext d
  let rs := List.replicate m c ++ List.replicate n b
  have h := rowPay_pair k a p S c b m n (fun j => if d = j then 1 else 0)
  unfold rowPay at h
  rw [countPay_select _ d _ (mean_vanish k a p S rs)] at h
  rw [h]
  simp_rw [countPay_shift n _ d _ (rowWeight_zero k a p S b n)]
  exact conv_sum m d _ _ (rowWeight_zero k a p S c m)

theorem pair_total (c b : RankRow α) (m n : ℕ) :
    let rs := List.replicate m c ++ List.replicate n b
    (∑ j ∈ range (rs.length+1), meanCounts k a p S rs j) =
      meanFactor k a p S 1 c ^ m * meanFactor k a p S 1 b ^ n := by
  simpa only [one_pow,mul_one] using mean_powers k a p S c b m n 1

#print axioms count_entry
#print axioms pair_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
