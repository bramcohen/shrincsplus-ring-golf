import RunOutputFailure

/-! UNTESTED. The exact output of an evaluated `Submission.run` under one hash: `readOutput` of
the final state of the evaluated `execute` when it exits `.success`, no output otherwise. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.run_output_eq (submission : Submission) (hash : Hash) (program : Program)
    (input : Input submission.sizes program) :
    (evalWithAnswerFn hash (submission.run program input)).output =
      (let e := evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
          (initialState submission program input))
       if e.exit = .success then
         some (readOutput submission.sizes submission.layout program e.state) else none) := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem Submission.run_output_of_success (submission : Submission) (hash : Hash)
    (program : Program) (input : Input submission.sizes program)
    (h : (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
      (initialState submission program input))).exit = .success) :
    (evalWithAnswerFn hash (submission.run program input)).output =
      some (readOutput submission.sizes submission.layout program
        (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
          (initialState submission program input))).state) := by
  rw [Submission.run_output_eq]
  simp [h]

#print axioms Submission.run_output_eq
end ShrincsGolf
