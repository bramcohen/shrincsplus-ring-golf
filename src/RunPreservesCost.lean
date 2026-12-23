import ShrincsGolf.Programs

/-! UNTESTED. `Submission.run` reports exactly the cycles and compressions of the evaluated
`Riscv.execute`, for every program and input, whatever the exit. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.run_cycles (submission : Submission) (hash : Hash) (program : Program)
    (input : Input submission.sizes program) :
    (evalWithAnswerFn hash (submission.run program input)).cycles =
      (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
        (initialState submission program input))).cycles := by
  simp [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem Submission.run_compressions (submission : Submission) (hash : Hash) (program : Program)
    (input : Input submission.sizes program) :
    (evalWithAnswerFn hash (submission.run program input)).compressions =
      (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
        (initialState submission program input))).compressions := by
  simp [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

#print axioms Submission.run_cycles
#print axioms Submission.run_compressions
end ShrincsGolf
