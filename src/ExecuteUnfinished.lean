import ExecuteHashCycles
import HashCallPositive
import InstructionCyclesPositive

/-! UNTESTED. An evaluated `Riscv.execute` run that ends `.unfinished` has spent at least as many
cycles as it had steps: every instruction and every hash call costs at least one cycle. -/

namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64

theorem execute_unfinished_steps_le (image : Image) (hash : Hash) :
    ∀ (steps : Nat) (state : MachineState),
      (evalWithAnswerFn hash (execute image steps state)).exit = .unfinished →
        steps ≤ (evalWithAnswerFn hash (execute image steps state)).cycles := by
  intro steps
  induction steps with
  | zero =>
    intro state _
    exact Nat.zero_le _
  | succ n ih =>
    intro state
    simp only [execute]
    repeat' split
    all_goals first
      | (intro h; simp at h; done)
      | (simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge]
         intro h
         have hp := hashCall_cycles_pos state
         have := ih _ h
         omega)
      | (simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge]
         intro h
         have hc := instructionCycles_pos ‹Instruction›
         have := ih _ h
         omega)

#print axioms execute_unfinished_steps_le
end ShrincsGolf.Riscv
