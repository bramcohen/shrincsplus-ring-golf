import ShrincsGolf.Statements

/-! UNTESTED. For signature size 2753 the compression limit `5024 * compressions ≤ 4121 * 2753`
is exactly `compressions ≤ 2258`, for every oracle and every input, rejected and failed runs
included: `4121 * 2753 = 11345113` and `5024 * 2258 = 11344192 ≤ 11345113 < 5024 * 2259`. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.verificationCompressionLimit_iff (submission : Submission)
    (hs : submission.sizes.signature = 2753) :
    submission.VerificationCompressionLimit ↔
      ∀ (hash : Hash) (input : Input submission.sizes .verify),
        (evalWithAnswerFn hash (submission.run .verify input)).compressions ≤ 2258 := by
  unfold Submission.VerificationCompressionLimit VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR
    VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR
  constructor
  · intro h hash input
    have := h hash input
    omega
  · intro h hash input
    have := h hash input
    omega

#print axioms Submission.verificationCompressionLimit_iff
end ShrincsGolf
