import Verification2752
namespace ShrincsGolf
open OracleComp OracleComp.EvalDist
set_option autoImplicit false

/-! Whole-run statement for the verify image (checklist 3.0.6), parametric in the cycle bound `C`
and the compression bound `N`, on top of `Alias29.U2752` (`Verification2752`): the 2,752
`size`/`legal` and `of_run_bounds` come from there. -/

/-- For every hash and every verify input, malformed ones included, the run exits within `C`
cycles and `N` compressions. -/
def Submission.VerifyWholeRun (submission : Submission) (C N : Nat) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    (evalWithAnswerFn hash (submission.run .verify input)).cycles ≤ C ∧
      (evalWithAnswerFn hash (submission.run .verify input)).compressions ≤ N

namespace Submission
variable {submission : Submission} {C N : Nat}

theorem VerifyWholeRun.cycles (h : submission.VerifyWholeRun C N) :
    submission.VerificationCycles C :=
  fun hash input => (h hash input).1

theorem VerifyWholeRun.compressionLimit (h : submission.VerifyWholeRun C N)
    (hN : VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * N ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * submission.sizes.signature) :
    submission.VerificationCompressionLimit :=
  fun hash input =>
    le_trans (Nat.mul_le_mul_left _ (h hash input).2) hN

theorem VerifyWholeRun.terminates (h : submission.VerifyWholeRun C N) (hC : C < CYCLE_LIMIT)
    (hash : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn hash (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (h hash input).1 hC

/-- At the 2,752 layout the machine-boundary bounds of `Alias29.U2752.of_run_bounds` give the
whole-run statement with `C = cycleBound` and `N = 2257`. -/
theorem VerifyWholeRun.of_run_bounds_2752 (s : Submission) (hs : s.sizes = Alias29.U2752.size)
    (bounds : ∀ (h : Hash) (input : Input s.sizes .verify),
      let r := evalWithAnswerFn h (Riscv.execute (s.image .verify) CYCLE_LIMIT
        (initialState s .verify input))
      r.compressions ≤ 2257 ∧ r.residual ≤ Alias29.Cycles.verifyAux) :
    s.VerifyWholeRun Alias29.U2752.cycleBound 2257 := by
  obtain ⟨hc, _, _, _⟩ := Alias29.U2752.of_run_bounds s hs bounds
  intro h input
  refine ⟨hc h input, ?_⟩
  have hb := (bounds h input).1
  rw [s.run_compressions]
  exact hb

end Submission
end ShrincsGolf
