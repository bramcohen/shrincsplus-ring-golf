import EvaluatedExecuteStable
import ExecuteUnfinished

/-! UNTESTED. A bounded run whose cycles are strictly below its own step allowance is complete.
With allowance `a ≤ CYCLE_LIMIT`, `cycles < a` rules out `unfinished` (an unfinished run has at
least as many cycles as steps, `execute_unfinished_steps_le`), and by extra-fuel stability the
bounded run equals the full execution at `CYCLE_LIMIT`. Zero allowance cannot satisfy the premise. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_execute_complete (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (ha : a ≤ CYCLE_LIMIT)
    (hc : (evalWithAnswerFn hash (Riscv.execute image a s)).cycles < a) :
    (evalWithAnswerFn hash (Riscv.execute image a s)).exit ≠ .unfinished ∧
      evalWithAnswerFn hash (Riscv.execute image CYCLE_LIMIT s) =
        evalWithAnswerFn hash (Riscv.execute image a s) := by
  have hne : (evalWithAnswerFn hash (Riscv.execute image a s)).exit ≠ .unfinished :=
    fun h => Nat.not_le_of_lt hc (execute_unfinished_steps_le image hash a s h)
  refine ⟨hne, ?_⟩
  have h := evaluated_execute_stable image hash a s (CYCLE_LIMIT - a) hne
  rwa [Nat.add_sub_cancel' ha] at h

#print axioms evaluated_execute_complete
end ShrincsGolfCandidate.M167_2832.Machine.Rv
