import VerifyBranchTerminates

/-! UNTESTED. `Submission.Termination` from one bound per program: keygen and signing bounds are
supplied separately, and the verify branch comes from the certified 2753 cycle ceiling. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.termination_of_cases (submission : Submission)
    (hk : ∀ (hash : Hash) (input : Input submission.sizes .keygen),
      (evalWithAnswerFn hash (submission.run .keygen input)).cycles < CYCLE_LIMIT)
    (hg : ∀ (hash : Hash) (input : Input submission.sizes .sign),
      (evalWithAnswerFn hash (submission.run .sign input)).cycles < CYCLE_LIMIT)
    (hv : ∀ (hash : Hash) (input : Input submission.sizes .verify),
      (evalWithAnswerFn hash (submission.run .verify input)).cycles < CYCLE_LIMIT) :
    submission.Termination := by
  intro hash program input
  cases program
  · exact hk hash input
  · exact hg hash input
  · exact hv hash input

theorem Submission.termination_of_cycle_ceiling (submission : Submission) {C : Nat}
    (hs : submission.sizes.signature = 2753)
    (hC : C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE)
    (hv : submission.VerificationCycles C)
    (hk : ∀ (hash : Hash) (input : Input submission.sizes .keygen),
      (evalWithAnswerFn hash (submission.run .keygen input)).cycles < CYCLE_LIMIT)
    (hg : ∀ (hash : Hash) (input : Input submission.sizes .sign),
      (evalWithAnswerFn hash (submission.run .sign input)).cycles < CYCLE_LIMIT) :
    submission.Termination :=
  Submission.termination_of_cases submission hk hg
    (fun hash input => Submission.verifyBranch_terminates submission hs hC hv hash input)

#print axioms Submission.termination_of_cycle_ceiling
end ShrincsGolf
