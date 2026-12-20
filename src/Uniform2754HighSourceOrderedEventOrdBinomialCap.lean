import Uniform2754HighSourceOrderedEventOrdRankMixPower

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- The final column includes the remainder after accounting for all
columns through the cap, just as in the finite table calculation. -/
theorem cap_sum (cap n : ℕ) (v F : ℕ → ℚ) (hv : ∀ j, n < j → v j = 0) :
    (∑ j ∈ range (n+1), v j * F (min cap j)) =
      (∑ j ∈ range (cap+1), v j * F j) +
        ((∑ j ∈ range (n+1), v j) - ∑ j ∈ range (cap+1), v j) * F cap := by
  let G := fun j => v j * (F (min cap j) - F cap)
  have he : (∑ j ∈ range (n+1), G j) = ∑ j ∈ range (cap+1), G j := by
    rcases le_total n cap with h | h
    · apply sum_subset (range_mono (Nat.succ_le_succ h))
      intro j _ hj
      rw [mem_range] at hj
      simp [G,hv j (by omega)]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    rw [mem_range] at hj
    simp [G,min_eq_left (show cap ≤ j by omega)]
  have hc : (∑ j ∈ range (cap+1), G j) =
      ∑ j ∈ range (cap+1), v j * (F j - F cap) := by
    apply sum_congr rfl
    intro j hj
    simp [G,min_eq_right (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [hc] at he
  simp only [G,mul_sub,sum_sub_distrib,←sum_mul] at he
  linarith

#print axioms cap_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
