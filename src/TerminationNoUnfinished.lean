import ExecuteUnfinished
import RunPreservesCost
import ShrincsGolf.Statements

/-! UNTESTED. Under `Submission.Termination` no run is cut off: the evaluated `execute` of every
program, input and oracle ends in `.success` or `.failure`, never `.unfinished`. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.Termination.not_unfinished {submission : Submission}
    (h : submission.Termination) (hash : Hash) (program : Program)
    (input : Input submission.sizes program) :
    (evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
      (initialState submission program input))).exit ≠ .unfinished := by
  intro hu
  have h1 := Riscv.execute_unfinished_steps_le (submission.image program) hash CYCLE_LIMIT
    (initialState submission program input) hu
  have h2 := h hash program input
  rw [Submission.run_cycles] at h2
  omega

#print axioms Submission.Termination.not_unfinished
end ShrincsGolf
