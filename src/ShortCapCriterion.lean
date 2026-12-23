import ShortVerificationIff

/-! UNTESTED. The short verification criterion for any declared cycle cap `C` with
`C + 1 ≤ CYCLE_LIMIT` (in particular any `C ≤ 550600`), at fuel `C + 1` and the same compression
ceiling 2258. The cycle cap and the compression limit hold exactly when the `C + 1`-step run has at
most `C` cycles and 2258 compressions for every hash and input. `ShortVerificationIff` is the case
`C = 550600`. Also the numeric side of the certificate: for a 2753-byte signature the per-byte
cycle allowance is exactly 550600, so `C ≤ sizes.signature * VERIFICATION_CYCLES_PER_BYTE` iff
`C ≤ 550600`. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem Submission.verificationLimits_iff_short_cap (submission : Submission)
    (hs : submission.sizes.signature = 2753) (C : Nat) (hC : C + 1 ≤ CYCLE_LIMIT) :
    (submission.VerificationCycles C ∧ submission.VerificationCompressionLimit) ↔
      ∀ (hash : Hash) (input : Input submission.sizes .verify),
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) (C + 1)
          (initialState submission .verify input))).cycles ≤ C ∧
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) (C + 1)
          (initialState submission .verify input))).compressions ≤ 2258 := by
  constructor
  · rintro ⟨hc, hk⟩ hash input
    rw [Submission.verificationCycles_iff_execute] at hc
    rw [Submission.verificationCompressionLimit_iff_execute submission hs] at hk
    have hm := evaluated_execute_mono (submission.image .verify) hash (C + 1)
      (initialState submission .verify input) (CYCLE_LIMIT - (C + 1))
    rw [Nat.add_sub_cancel' hC] at hm
    exact ⟨hm.1.trans (hc hash input), hm.2.trans (hk hash input)⟩
  · intro h
    have key : ∀ (hash : Hash) (input : Input submission.sizes .verify),
        evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
          (initialState submission .verify input)) =
        evalWithAnswerFn hash (Riscv.execute (submission.image .verify) (C + 1)
          (initialState submission .verify input)) := by
      intro hash input
      have hc := (h hash input).1
      exact (evaluated_execute_complete (submission.image .verify) hash (C + 1)
        (initialState submission .verify input) hC (by omega)).2
    refine ⟨?_, ?_⟩
    · rw [Submission.verificationCycles_iff_execute]
      intro hash input
      rw [key hash input]
      exact (h hash input).1
    · rw [Submission.verificationCompressionLimit_iff_execute submission hs]
      intro hash input
      rw [key hash input]
      exact (h hash input).2

theorem Submission.cycle_cap_iff (submission : Submission)
    (hs : submission.sizes.signature = 2753) (C : Nat) :
    C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ↔ C ≤ 550600 := by
  rw [hs]
  unfold VERIFICATION_CYCLES_PER_BYTE
  omega

#print axioms Submission.verificationLimits_iff_short_cap
end ShrincsGolf
