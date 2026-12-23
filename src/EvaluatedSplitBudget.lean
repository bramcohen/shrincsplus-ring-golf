import EvaluatedExecuteSplit

/-! UNTESTED. Residual allowances after an `a`-step prefix, from `evaluated_execute_split`. With
`Y` the evaluated `a`-step result: if it is terminal the total charge is `Y`'s; if it is unfinished
the total is `Y`'s plus the evaluated continuation from the state reached. Hence the total fits a
bound `K` exactly when the prefix fits and, if unfinished, the continuation fits the residual
`K - Y.charge`. The boundary is included (continuation equal to the residual gives total `K`), which
for compressions at `K = 2258` is the exact equality case. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem split_compressions_unfinished (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (b : Nat) (hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished) :
    (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).compressions =
      (evalWithAnswerFn hash (Riscv.execute image a s)).compressions +
        (evalWithAnswerFn hash (Riscv.execute image b
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).compressions := by
  rw [evaluated_execute_split image hash a s b]
  simp only [resume, hu, if_true, Execution.charge_compressions]
  omega

theorem split_compressions_terminal (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (b : Nat) (hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit ≠ .unfinished) :
    (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).compressions =
      (evalWithAnswerFn hash (Riscv.execute image a s)).compressions := by
  rw [evaluated_execute_split image hash a s b, resume_of_ne _ _ hu]

theorem split_cycles_unfinished (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (b : Nat) (hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished) :
    (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).cycles =
      (evalWithAnswerFn hash (Riscv.execute image a s)).cycles +
        (evalWithAnswerFn hash (Riscv.execute image b
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).cycles := by
  rw [evaluated_execute_split image hash a s b]
  simp only [resume, hu, if_true, Execution.charge_cycles]
  omega

theorem split_cycles_terminal (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (b : Nat) (hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit ≠ .unfinished) :
    (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).cycles =
      (evalWithAnswerFn hash (Riscv.execute image a s)).cycles := by
  rw [evaluated_execute_split image hash a s b, resume_of_ne _ _ hu]

/-- Total compressions fit `K` iff the prefix fits and, when unfinished, the continuation fits the
residual `K - prefix`. -/
theorem split_compressions_le_iff (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (b K : Nat) :
    (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).compressions ≤ K ↔
      (evalWithAnswerFn hash (Riscv.execute image a s)).compressions ≤ K ∧
      ((evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished →
        (evalWithAnswerFn hash (Riscv.execute image b
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).compressions ≤
            K - (evalWithAnswerFn hash (Riscv.execute image a s)).compressions) := by
  by_cases hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished
  · rw [split_compressions_unfinished image hash a s b hu]
    constructor
    · intro h
      exact ⟨by omega, fun _ => by omega⟩
    · rintro ⟨h1, h2⟩
      have := h2 hu
      omega
  · rw [split_compressions_terminal image hash a s b hu]
    exact ⟨fun h => ⟨h, fun h' => absurd h' hu⟩, fun h => h.1⟩

/-- The same for cycles. -/
theorem split_cycles_le_iff (image : Image) (hash : Hash) (a : Nat) (s : MachineState)
    (b K : Nat) :
    (evalWithAnswerFn hash (Riscv.execute image (a + b) s)).cycles ≤ K ↔
      (evalWithAnswerFn hash (Riscv.execute image a s)).cycles ≤ K ∧
      ((evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished →
        (evalWithAnswerFn hash (Riscv.execute image b
          (evalWithAnswerFn hash (Riscv.execute image a s)).state)).cycles ≤
            K - (evalWithAnswerFn hash (Riscv.execute image a s)).cycles) := by
  by_cases hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished
  · rw [split_cycles_unfinished image hash a s b hu]
    constructor
    · intro h
      exact ⟨by omega, fun _ => by omega⟩
    · rintro ⟨h1, h2⟩
      have := h2 hu
      omega
  · rw [split_cycles_terminal image hash a s b hu]
    exact ⟨fun h => ⟨h, fun h' => absurd h' hu⟩, fun h => h.1⟩

#print axioms split_compressions_le_iff
end ShrincsGolfCandidate.M167_2832.Machine.Rv
