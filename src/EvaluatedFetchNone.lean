import ShrincsGolf.Programs
namespace ShrincsGolf.Riscv
open OracleComp RiscvZkvm.Rv64
theorem evaluated_fetch_none {image : Image} {s : MachineState} (hash : Hash) (fuel : Nat)
  (hf : fetch image s = none) :
  evalWithAnswerFn hash (execute image (fuel + 1) s) =
   { exit := .failure, state := s, cycles := 0, compressions := 0 } := by
 simp [execute, hf, evalWithAnswerFn_pure]
#print axioms evaluated_fetch_none
end ShrincsGolf.Riscv
