import Alias29Sim
namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
theorem evaluated_halt {image : Image} {s : MachineState} (hash : Hash) (fuel : Nat)
  (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64) :
  evalWithAnswerFn hash (Riscv.execute image (fuel + 1) s) =
   { exit := if s.getReg .x10 = 0 then .success else .failure, state := s, cycles := 1,
     compressions := 0 } := by
 rw [execute_halt fuel hf ht0, evalWithAnswerFn_pure]
#print axioms evaluated_halt
end ShrincsGolfCandidate.S2795.Machine.Base
