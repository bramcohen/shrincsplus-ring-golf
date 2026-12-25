import ShortChanceApply

/-! The retry loop in its absolute form (CHECKLIST section 3, completeness).

A table `f n k` (attempts `n`, rejections left `k`) with `f 0 k ≤ 1`, `f n 0 ≤ 1` and the
recurrence `f (n+1) (k+1) ≤ s * f n (k+1) + r * f n k`, with the skip weight `s ≤ 1 - 1/120000`
and the retry weight `r ≤ 1/10^10`, satisfies `f (2^25) 26 ≤ 1/2^395`: this is
`RetryBudget.table_end_R` (ShortChance) with the table read at rejections used `j = 26 - k`.
Only the two weight bounds enter; no layout value. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section
set_option autoImplicit false

theorem frames_tail (f : ℕ → ℕ → ℚ) (s r : ℚ) (hs0 : 0 ≤ s) (hs : s ≤ 1 - 1/120000)
    (hr0 : 0 ≤ r) (hr : r ≤ 1/10^10) (start : ∀ k, f 0 k ≤ 1) (stop : ∀ n, f n 0 ≤ 1)
    (recurrence : ∀ n k, f (n+1) (k+1) ≤ s * f n (k+1) + r * f n k) :
    f (2^25) 26 ≤ 1/2^395 := by
  have hsR : (s : ℝ) ≤ 1 - 1/120000 := by
    have h0 := (Rat.cast_le (K := ℝ)).mpr hs
    push_cast at h0
    exact h0
  have hrR : (r : ℝ) ≤ 1/10^10 := by
    have h0 := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at h0
    exact h0
  have key := table_end_R (fun n j => ((f n (26 - j) : ℚ) : ℝ)) (S := (s : ℝ)) (r := (r : ℝ))
    (by exact_mod_cast hs0) (by unfold R; push_cast; linarith) (by exact_mod_cast hr0)
    (hrR.trans (by norm_num))
    (by
      intro n j h
      show ((f n (26 - j) : ℚ) : ℝ) ≤ 1
      rcases h with rfl | h
      · exact_mod_cast start _
      · rw [Nat.sub_eq_zero_of_le h]
        exact_mod_cast stop n)
    (by
      intro n j hj
      show ((f (n + 1) (26 - j) : ℚ) : ℝ) ≤
        (s : ℝ) * ((f n (26 - j) : ℚ) : ℝ) + (r : ℝ) * ((f n (26 - (j + 1)) : ℚ) : ℝ)
      rw [show 26 - j = (26 - (j + 1)) + 1 by omega]
      have h : ((f (n + 1) (26 - (j + 1) + 1) : ℚ) : ℝ) ≤
          (s : ℝ) * ((f n (26 - (j + 1) + 1) : ℚ) : ℝ) +
            (r : ℝ) * ((f n (26 - (j + 1)) : ℚ) : ℝ) := by
        exact_mod_cast recurrence n (26 - (j + 1))
      exact h)
    (n := 2^25) le_rfl
  simp only [Nat.sub_zero] at key
  have u : ((f (2^25) 26 : ℚ) : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) := by
    push_cast
    exact key
  exact_mod_cast u

#print axioms frames_tail
end
end Short2755.Primary.RootGame.RetryBudget
