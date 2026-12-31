import RunPreservesCost
namespace ShrincsGolf
open OracleComp
theorem Submission.run_output_isSome_iff (submission : Submission) (hash : Hash)
  (program : Program) (input : Input submission.sizes program) :
  (evalWithAnswerFn hash (submission.run program input)).output.isSome = true ↔
   (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
     (initialState submission program input))).exit = .success := by
 simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
 split <;> simp_all
end ShrincsGolf
