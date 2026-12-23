import RunPreservesCost

/-! UNTESTED. `Submission.run` returns no output exactly when the evaluated `execute` does not end
in `.success`, and its charge is the execute charge in either case (`run_cycles` and
`run_compressions`), so failed and unfinished runs stay charged. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.run_output_eq_none_iff (submission : Submission) (hash : Hash)
    (program : Program) (input : Input submission.sizes program) :
    (evalWithAnswerFn hash (submission.run program input)).output = none ↔
      (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
        (initialState submission program input))).exit ≠ .success := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  split <;> simp_all

theorem Submission.run_output_isSome_iff (submission : Submission) (hash : Hash)
    (program : Program) (input : Input submission.sizes program) :
    (evalWithAnswerFn hash (submission.run program input)).output.isSome = true ↔
      (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
        (initialState submission program input))).exit = .success := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  split <;> simp_all

#print axioms Submission.run_output_eq_none_iff
end ShrincsGolf
