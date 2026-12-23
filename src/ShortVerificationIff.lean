import EvaluatedExecuteMono
import ShortVerification

/-! UNTESTED. The shortened verification check is equivalent to the full execution limits. The
forward direction is monotonicity: the 550601-step run charges no more than the run at
`CYCLE_LIMIT` (`evaluated_execute_mono` with the remaining fuel). The reverse is `ShortVerification`.
Failing inputs are included, since only cycles and compressions are compared. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem Submission.verificationLimits_iff_short (submission : Submission)
    (hs : submission.sizes.signature = 2753) :
    (submission.VerificationCycles 550600 ∧ submission.VerificationCompressionLimit) ↔
      ∀ (hash : Hash) (input : Input submission.sizes .verify),
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) 550601
          (initialState submission .verify input))).cycles ≤ 550600 ∧
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) 550601
          (initialState submission .verify input))).compressions ≤ 2258 := by
  constructor
  · rintro ⟨hc, hk⟩ hash input
    rw [Submission.verificationCycles_iff_execute] at hc
    rw [Submission.verificationCompressionLimit_iff_execute submission hs] at hk
    have hlim : 550601 ≤ CYCLE_LIMIT := by unfold CYCLE_LIMIT; norm_num
    have hm := evaluated_execute_mono (submission.image .verify) hash 550601
      (initialState submission .verify input) (CYCLE_LIMIT - 550601)
    rw [Nat.add_sub_cancel' hlim] at hm
    exact ⟨hm.1.trans (hc hash input), hm.2.trans (hk hash input)⟩
  · exact Submission.verificationLimits_of_short submission hs

#print axioms Submission.verificationLimits_iff_short
end ShrincsGolf
