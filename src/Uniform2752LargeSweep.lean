import Uniform2752LargeCut

/-!
# The Sweep row of the high-load cut (item 10, `hs` of `large_rows`)

For loads `q ≥ 46` the row of `docs/reduction/Uniform2754WorkerThreeLarge.md` §1 bounds the whole
union by `Pr[Event.regular]` (`Uniform2754WorkerThreeEarlySweep.md` §1). Its ticks are the
"46 to last supported load" column of the table in `Uniform2754WorkerThreeEarly.md` §1:
1,199,707, 4,037,459 and 47,150 at widths 16, 32, 64.

* `union_le_regular` (proved): every `deepAt j` requires `Event.regular`, so
  `unionProb k n ≤ Pr[Event.regular]`.
* `sweep_row` gives exactly the hypothesis `hs` of `large_rows` with `s₁ = 5,284,316`, from two
  named hypotheses, both unrefereed and both script output:
  - `hR`, Sweep §1: `Pr[Event.regular] ≤ Rp k q` on every live pair with `q ≥ 46`, where `Rp`
    is any rational family (the note's `R⁺(u,q)` of Sweep §5);
  - `h16`, `h32`, `h64`, Early §1: the weighted sums of `Rp` per width are at most the
    tabulated ticks. The note rounds each product up once, which only increases the left side.

Hypotheses, satisfiable together: take `Rp k q := Pr[Event.regular]` itself, which makes `hR` an
equality. The three sums are then the true row values, which the note claims are below the
tabulated ticks.
-/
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

/-- The weighted sum of `Rp` over the live pairs `q ≥ 46` at one width. -/
def sweepSum (Rp : Fin 3 → ℕ → ℚ) (k : Fin 3) : ℚ :=
  ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
    2^20 * 10^6 * weightW k (i+1) * Rp k (i+1) else 0)

/-- The Sweep row: exactly `hs` of `large_rows` at `s₁ = 5,284,316`. -/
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

end
end Short2755.Primary.RootGame.Alias29.Reentry
