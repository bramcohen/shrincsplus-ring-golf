import ShortChanceInduct

/-! UNTESTED. A rational failure table indexed like `RetryBudget.envelope` (attempts n, rejections LEFT k), with
the envelope's boundary and recurrence hypotheses but the short rate premise b - a ≤ b/65536 assumed explicitly,
is at most 1/2^395 at 2^25 attempts and 26 rejections left. Proof: read it at k = 26 - j and apply
`le_shortChance`. -/
namespace Short2755.Primary.RootGame.RetryBudget
noncomputable section

/-- UNTESTED. Short bound for an envelope-style rational table. -/
theorem table_short_rat (G : ℕ → ℕ → ℚ) (a b : ℚ) (ha : 1/120000 ≤ a) (hb : b - a ≤ b/65536)
    (le : a ≤ b) (unit : b ≤ 1) (start : ∀ k, G 0 k ≤ 1) (stop : ∀ n, G n 0 ≤ 1)
    (recurrence : ∀ n k, G (n + 1) (k + 1) ≤ (1 - b) * G n (k + 1) + (b - a) * G n k) :
    G (2^25) 26 ≤ 1/2^395 := by
  have ha' : (1/120000 : ℝ) ≤ a := by
    have h0 := (Rat.cast_le (K := ℝ)).mpr ha
    push_cast at h0
    exact h0
  have hb' : (b : ℝ) - a ≤ b/65536 := by exact_mod_cast hb
  have le' : (a : ℝ) ≤ b := by exact_mod_cast le
  have unit' : (b : ℝ) ≤ 1 := by exact_mod_cast unit
  have key := le_shortChance (fun n j => ((G n (26 - j) : ℚ) : ℝ)) (S := 1 - (b : ℝ)) (r := (b : ℝ) - a)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by
      intro n j h
      show ((G n (26 - j) : ℚ) : ℝ) ≤ 1
      rcases h with rfl | h
      · exact_mod_cast start _
      · rw [Nat.sub_eq_zero_of_le h]
        exact_mod_cast stop n)
    (by
      intro n j hj
      show ((G (n + 1) (26 - j) : ℚ) : ℝ) ≤
        (1 - (b : ℝ)) * ((G n (26 - j) : ℚ) : ℝ) + ((b : ℝ) - a) * ((G n (26 - (j + 1)) : ℚ) : ℝ)
      rw [show 26 - j = (26 - (j + 1)) + 1 by omega]
      have r : ((G (n + 1) (26 - (j + 1) + 1) : ℚ) : ℝ) ≤
          (1 - (b : ℝ)) * ((G n (26 - (j + 1) + 1) : ℚ) : ℝ) +
            ((b : ℝ) - a) * ((G n (26 - (j + 1)) : ℚ) : ℝ) := by
        exact_mod_cast recurrence n (26 - (j + 1))
      exact r)
    (2^25) 0
  have t := key.trans shortChance_25
  simp only [Nat.sub_zero] at t
  have u : ((G (2^25) 26 : ℚ) : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) := by
    push_cast
    exact t
  exact_mod_cast u

#print axioms table_short_rat
end
end Short2755.Primary.RootGame.RetryBudget
