import ShrincsGolf.Parameters

/-! Section 3.2. Count the failure of the top search once per key.
These are budget identities for the reported predecessor bound. Proving
that the candidate meets that bound remains a separate obligation. -/

namespace ShrincsGolf.Submission
set_option autoImplicit false
set_option exponentiation.threshold 512

/-- The remaining amount per message if the top event uses its entire allowance. -/
theorem top_search_room :
    (717 : ENNReal) / 2^142 + 2^256 * (15667 / 2^398) = FAILURE := by
  have h := congrArg ENNReal.ofReal (show
      (717 : ℝ) / 2^142 + 2^256 * (15667 / 2^398) = 1 / 2^128 by norm_num)
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow] at h
  simpa [FAILURE] using h

/-- Budget input for completeness_of_lost_key_run. All failures other
than the top event belong in the per-message bound. -/
theorem top_search_budget {eK eT : ENNReal}
    (key : eK ≤ 717 / 2^142) (tail : eT ≤ 15667 / 2^398) :
    eK + 2^256 * eT ≤ FAILURE :=
  (add_le_add key (mul_le_mul_right tail _)).trans_eq top_search_room

/-- At 2⁻³⁸⁹ for retries and 2⁻³⁸⁸ for reaching the block cutoff, the
key event and both tails use 2,253 of the 16,384 units in the total budget. -/
theorem top_search_with_cutoff :
    (717 : ENNReal) / 2^142 + 2^256 * (1 / 2^389 + 1 / 2^388) = 2253 / 16384 * FAILURE := by
  have h := congrArg ENNReal.ofReal (show
      (717 : ℝ) / 2^142 + 2^256 * (1 / 2^389 + 1 / 2^388) =
        2253 / 16384 * (1 / 2^128) by norm_num)
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow] at h
  simpa [FAILURE] using h

/-- If 2⁻³⁹⁵ pays for the entire per-message tail, including any faults. -/
theorem top_search_frames :
    (717 : ENNReal) / 2^142 + 2^256 * (1 / 2^395) = 725 / 16384 * FAILURE := by
  have h := congrArg ENNReal.ofReal (show
      (717 : ℝ) / 2^142 + 2^256 * (1 / 2^395) =
        725 / 16384 * (1 / 2^128) by norm_num)
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow] at h
  simpa [FAILURE] using h

#print axioms top_search_room
#print axioms top_search_budget
#print axioms top_search_with_cutoff
#print axioms top_search_frames
end ShrincsGolf.Submission
