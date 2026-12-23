import ShortRunResult
import ShortCapCriterion

/-! UNTESTED. The actual verify run from the `C + 1`-step execution of the cap criterion, for any
`C` with `C + 1 ≤ CYCLE_LIMIT`, `C = 0` included. If that run has at most `C` cycles then it is
strictly below its fuel `C + 1`, hence complete: the run's cycles are at most `C` (so strictly below
`CYCLE_LIMIT`), its compressions are those of the `C + 1`-step run, and it has an output exactly when
that run exits successfully. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.verify_run_of_short_cap (submission : Submission) (hash : Hash)
    (input : Input submission.sizes .verify) (C : Nat) (hC : C + 1 ≤ CYCLE_LIMIT)
    (h : (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) (C + 1)
      (initialState submission .verify input))).cycles ≤ C) :
    (evalWithAnswerFn hash (submission.run .verify input)).cycles ≤ C ∧
      (evalWithAnswerFn hash (submission.run .verify input)).cycles < CYCLE_LIMIT ∧
      (evalWithAnswerFn hash (submission.run .verify input)).compressions =
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) (C + 1)
          (initialState submission .verify input))).compressions ∧
      ((evalWithAnswerFn hash (submission.run .verify input)).output.isSome = true ↔
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) (C + 1)
          (initialState submission .verify input))).exit = .success) := by
  have hc : (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) (C + 1)
      (initialState submission .verify input))).cycles < C + 1 := by omega
  have hr := Submission.run_eq_short submission hash .verify input (C + 1) hC hc
  refine ⟨by rw [hr.1]; exact h, by rw [hr.1]; omega, hr.2, ?_⟩
  exact Submission.verify_output_short submission hash input (C + 1) hC hc

#print axioms Submission.verify_run_of_short_cap
end ShrincsGolf
