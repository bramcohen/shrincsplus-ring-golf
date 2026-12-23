import RunPreservesCost
import VerificationCompressionCeiling
import VerificationCycleCeiling

/-! UNTESTED. For signature size 2753 the two verification fields of a certificate say exactly
that the evaluated `Riscv.execute` of the verifier stays within the cycle ceiling and within
2258 compressions, for every oracle and every input, whether the run succeeds, fails or rejects. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.verificationCycles_iff_execute (submission : Submission) (C : Nat) :
    submission.VerificationCycles C ↔
      ∀ (hash : Hash) (input : Input submission.sizes .verify),
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
          (initialState submission .verify input))).cycles ≤ C := by
  unfold Submission.VerificationCycles
  simp only [Submission.run_cycles]

theorem Submission.verificationCompressionLimit_iff_execute (submission : Submission)
    (hs : submission.sizes.signature = 2753) :
    submission.VerificationCompressionLimit ↔
      ∀ (hash : Hash) (input : Input submission.sizes .verify),
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
          (initialState submission .verify input))).compressions ≤ 2258 := by
  rw [Submission.verificationCompressionLimit_iff submission hs]
  simp only [Submission.run_compressions]

#print axioms Submission.verificationCycles_iff_execute
#print axioms Submission.verificationCompressionLimit_iff_execute
end ShrincsGolf
