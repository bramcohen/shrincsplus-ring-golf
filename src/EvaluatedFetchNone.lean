import ShrincsGolf.Programs

/-! UNTESTED. Evaluated `execute` at positive fuel on a state with no instruction at the program
counter returns exactly a failure: the state unchanged, zero cycles and zero compressions. This is
the `none` branch of `fetch` in the definition of `execute`, which charges nothing. -/

namespace ShrincsGolf.Riscv
open OracleComp RiscvZkvm.Rv64

theorem evaluated_fetch_none {image : Image} {s : MachineState} (hash : Hash) (fuel : Nat)
    (hf : fetch image s = none) :
    evalWithAnswerFn hash (execute image (fuel + 1) s) =
      { exit := .failure, state := s, cycles := 0, compressions := 0 } := by
  simp [execute, hf, evalWithAnswerFn_pure]

#print axioms evaluated_fetch_none
end ShrincsGolf.Riscv
