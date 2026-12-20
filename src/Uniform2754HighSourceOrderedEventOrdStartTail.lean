import Uniform2754HighSourceOrderedEventOrdStartCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (n : ℕ)

/-- The final coefficient can be evaluated as a direct nonnegative
upper-tail sum, avoiding subtraction of nearly equal numbers. -/
def ownerTail := ∑ j ∈ range (n+1) with 16 ≤ j, initialWeights k n j

theorem tail_eq :
    ownerTail k n = 1 - ∑ j ∈ range 16, initialWeights k n j := by
  have he : (∑ j ∈ range (n+1) with j < 16, initialWeights k n j) =
      ∑ j ∈ range 16, initialWeights k n j := by
    apply sum_subset
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    intro i hi hn
    have h : ¬ i < n+1 := fun ht => hn (mem_filter.mpr ⟨mem_range.mpr ht,mem_range.mp hi⟩)
    exact initial_zero k n i (by omega)
  have h := sum_filter_add_sum_filter_not (range (n+1)) (fun j => j < 16) (initialWeights k n)
  rw [he,initial_total] at h
  simp only [not_lt] at h
  unfold ownerTail
  linarith

theorem price_tail (F : ℕ → ℚ) :
    initialPrice k n F =
      (∑ j ∈ range 16, initialWeights k n j * F j) + ownerTail k n * F 16 := by
  rw [initialPrice,tail_eq,sum_range_succ (n := 16),sum_range_succ (n := 16)]
  ring

#print axioms price_tail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
