import EvaluatedExecuteSplit

/-! UNTESTED. Observed cycles and compressions are monotone in the fuel, unfinished runs included.
By `evaluated_execute_split`, the longer run is the shorter result when that is terminal, and the
shorter result's charges plus a nonnegative tail when it is unfinished. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_execute_mono (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (b : Nat) :
    (evalWithAnswerFn hash (Riscv.execute image a s)).cycles ≤
        (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).cycles ∧
      (evalWithAnswerFn hash (Riscv.execute image a s)).compressions ≤
        (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).compressions := by
  rw [evaluated_execute_split image hash a s b]
  by_cases hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished
  · simp only [resume, hu, if_true, Execution.charge_cycles, Execution.charge_compressions]
    constructor <;> omega
  · simp only [resume, hu, if_false]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

#print axioms evaluated_execute_mono
end ShrincsGolfCandidate.M167_2832.Machine.Rv

-- rss41001
