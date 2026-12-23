import EvaluatedCapFinish
import VerificationExecCeilings

/-! UNTESTED. Both 2753 verification limits from the execution at 550601 steps, strictly above the
cap of 550600 cycles. If for every hash and input that bounded run has at most 550600 cycles and
2258 compressions, then `capfinish` makes it complete and equal to the full run, so the limits hold
at `CYCLE_LIMIT`. No success is assumed: rejecting and failing inputs are covered. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem Submission.verificationLimits_of_short (submission : Submission)
    (hs : submission.sizes.signature = 2753)
    (h : ∀ (hash : Hash) (input : Input submission.sizes .verify),
      (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) 550601
        (initialState submission .verify input))).cycles ≤ 550600 ∧
      (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) 550601
        (initialState submission .verify input))).compressions ≤ 2258) :
    submission.VerificationCycles 550600 ∧ submission.VerificationCompressionLimit := by
  have key : ∀ (hash : Hash) (input : Input submission.sizes .verify),
      evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
        (initialState submission .verify input)) =
      evalWithAnswerFn hash (Riscv.execute (submission.image .verify) 550601
        (initialState submission .verify input)) := by
    intro hash input
    have hlim : 550601 ≤ CYCLE_LIMIT := by unfold CYCLE_LIMIT; norm_num
    have hc := (h hash input).1
    exact (evaluated_execute_complete (submission.image .verify) hash 550601
      (initialState submission .verify input) hlim (by omega)).2
  refine ⟨?_, ?_⟩
  · rw [Submission.verificationCycles_iff_execute]
    intro hash input
    rw [key hash input]
    exact (h hash input).1
  · rw [Submission.verificationCompressionLimit_iff_execute submission hs]
    intro hash input
    rw [key hash input]
    exact (h hash input).2

#print axioms Submission.verificationLimits_of_short
end ShrincsGolf
