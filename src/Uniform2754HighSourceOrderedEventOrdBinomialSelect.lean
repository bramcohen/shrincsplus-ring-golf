import Uniform2754HighSourceOrderedEventOrdBinomialSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem countPay_select (n d : ℕ) (v : ℕ → ℚ) (hv : ∀ j, n < j → v j = 0) :
    countPay n v (fun j => if d = j then 1 else 0) = v d := by
  unfold countPay
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range]
  split
  · rfl
  exact (hv d (by omega)).symm

theorem countPay_shift (n i d : ℕ) (v : ℕ → ℚ) (hv : ∀ j, n < j → v j = 0) :
    countPay n v (fun j => if d = i+j then 1 else 0) =
      if i ≤ d then v (d-i) else 0 := by
  by_cases hi : i ≤ d
  · rw [if_pos hi,←countPay_select n (d-i) v hv]
    apply congrArg (countPay n v)
    funext j
    simp only [show d = i+j ↔ d-i = j by omega]
  rw [if_neg hi]
  have he : ∀ j, d ≠ i+j := by intro j; omega
  simp [countPay,he]

def convEntry (v w : ℕ → ℚ) (d : ℕ) :=
  ∑ i ∈ range (d+1), v i * w (d-i)

theorem conv_sum (m d : ℕ) (v w : ℕ → ℚ) (hv : ∀ i, m < i → v i = 0) :
    countPay m v (fun i => if i ≤ d then w (d-i) else 0) = convEntry v w d := by
  let f := fun i => v i * (if i ≤ d then w (d-i) else 0)
  apply Eq.trans (b := ∑ i ∈ range (d+1), f i)
  · unfold countPay
    change (∑ i ∈ range (m+1), f i) = _
    rcases le_total m d with h | h
    · apply sum_subset (range_mono (Nat.succ_le_succ h))
      intro i _ hi
      rw [mem_range] at hi
      simp [f,hv i (by omega)]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    rw [mem_range] at hi
    simp [f,show ¬ i ≤ d by omega]
  apply sum_congr rfl
  intro i hi
  simp [f,Nat.le_of_lt_succ (mem_range.mp hi)]

#print axioms conv_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
