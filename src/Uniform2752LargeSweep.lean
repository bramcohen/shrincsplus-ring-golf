import Uniform2752LargeCut
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
theorem union_le_regular (k : Fin 3) (n : ℕ) :
  unionProb k n ≤ prob n (fun a r => Event.regular k a r) := by
 unfold unionProb prob
 refine avgMono fun a => avgMono fun r => ?_
 unfold Masks.ind
 by_cases h : ∃ j < 44, deepAt j k n a r
 · obtain ⟨j, -, hj⟩ := h
   rw [if_pos ⟨j, (by exact hj.2.1 : j < 44), hj⟩, if_pos hj.1]
 · rw [if_neg h]; split_ifs <;> norm_num
def sweepSum (Rp : Fin 3 → ℕ → ℚ) (k : Fin 3) : ℚ :=
 ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
   2^20 * 10^6 * weightW k (i+1) * Rp k (i+1) else 0)
theorem sweep_row (Rp : Fin 3 → ℕ → ℚ)
  (hR : ∀ (k : Fin 3) (i : ℕ), live k i → 46 ≤ i + 1 →
    prob (i+1) (fun a r => Event.regular k a r) ≤ Rp k (i+1))
  (h16 : sweepSum Rp 0 ≤ 1199707) (h32 : sweepSum Rp 1 ≤ 4037459)
  (h64 : sweepSum Rp 2 ≤ 47150) :
  ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
    2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316 := by
 have step : ∀ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
   2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ sweepSum Rp k := by
  intro k
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · have hc : (0:ℚ) ≤ 2^20 * 10^6 * weightW k (i+1) := by
     have := weightW_nonneg k (i+1); positivity
    exact mul_le_mul_of_nonneg_left ((union_le_regular k (i+1)).trans (hR k i h.1 h.2)) hc
  · exact le_rfl
 rw [Fin.sum_univ_three]
 have := step 0; have := step 1; have := step 2
 linarith
#print axioms union_le_regular
#print axioms sweep_row
end
end Short2755.Primary.RootGame.Alias29.Reentry
