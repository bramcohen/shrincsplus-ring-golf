import ShrincsGolf.Statements
namespace ShrincsGolf
open OracleComp OracleComp.EvalDist
set_option autoImplicit false

/-- The whole-run theorem for the verify image (checklist 3.0.6), parametric in the
submission, the cycle bound `C` and the compression bound `N`: for every hash and every verify
input, malformed ones included, the run exits within `C` cycles and `N` compressions. -/
def Submission.VerifyWholeRun (submission : Submission) (C N : Nat) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    (evalWithAnswerFn hash (submission.run .verify input)).cycles ≤ C ∧
      (evalWithAnswerFn hash (submission.run .verify input)).compressions ≤ N

namespace Submission
variable {submission : Submission} {C N : Nat}

/-- The cycle part is the certificate field `VerificationCycles C`. -/
theorem VerifyWholeRun.cycles (h : submission.VerifyWholeRun C N) :
    submission.VerificationCycles C :=
  fun hash input => (h hash input).1

/-- The compression part gives the certificate field `VerificationCompressionLimit` once the
fixed count `N` is within the allowance for the signature size (arithmetic on `N` and `S`). -/
theorem VerifyWholeRun.compressionLimit (h : submission.VerifyWholeRun C N)
    (hN : VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * N ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * submission.sizes.signature) :
    submission.VerificationCompressionLimit :=
  fun hash input =>
    le_trans (Nat.mul_le_mul_left _ (h hash input).2) hN

/-- The verify part of `Termination`: a run within `C < CYCLE_LIMIT` cycles never reaches the
limit. -/
theorem VerifyWholeRun.terminates (h : submission.VerifyWholeRun C N) (hC : C < CYCLE_LIMIT)
    (hash : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn hash (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (h hash input).1 hC

end Submission
end ShrincsGolf
