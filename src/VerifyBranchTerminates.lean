import VerificationCycleCeiling

/-! UNTESTED. The verify branch of `Submission.Termination`: a certified cycle ceiling `C` for
signature size 2753 keeps every verification run, rejected ones included, below `CYCLE_LIMIT`. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.verifyBranch_terminates (submission : Submission) {C : Nat}
    (hs : submission.sizes.signature = 2753)
    (hC : C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE)
    (hv : submission.VerificationCycles C) (hash : Hash)
    (input : Input submission.sizes .verify) :
    (evalWithAnswerFn hash (submission.run .verify input)).cycles < CYCLE_LIMIT := by
  have h1 := hv hash input
  have h2 := (Submission.verificationCycleCeiling_iff submission hs C).1 hC
  unfold CYCLE_LIMIT
  omega

#print axioms Submission.verifyBranch_terminates
end ShrincsGolf
