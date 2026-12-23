import ShrincsGolf.Programs

/-! UNTESTED. The evaluated `execute` at zero fuel is unfinished at the given state with zero
cycles and zero compressions. `ExecuteUnfinished` bounds the steps of an unfinished run but does
not state this equality. -/

namespace ShrincsGolf.Riscv
open OracleComp RiscvZkvm.Rv64

theorem evaluated_execute_zero (image : Image) (hash : Hash) (s : MachineState) :
    evalWithAnswerFn hash (execute image 0 s) =
      { exit := .unfinished, state := s, cycles := 0, compressions := 0 } := by
  simp [execute, evalWithAnswerFn_pure]

#print axioms evaluated_execute_zero
end ShrincsGolf.Riscv
