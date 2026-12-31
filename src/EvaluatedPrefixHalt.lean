import Alias29Rv
import EvaluatedHalt
namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base
theorem evaluated_prefix_halt {image : Image} {s t : MachineState} {k c : Nat}
  (h : Steps image s k c t) (hash : Hash) (fuel : Nat)
  (hf : fetch image t = some (.base .ECALL)) (ht0 : t.getReg .x5 = 1#64) :
  evalWithAnswerFn hash (Riscv.execute image (fuel + 1 + k) s) =
   { exit := if t.getReg .x10 = 0 then .success else .failure, state := t,
     cycles := c + 1, compressions := 0 } := by
 rw [Steps.execute h (fuel + 1), evalWithAnswerFn_map, evaluated_halt hash fuel hf ht0]
 simp [Execution.charge]
#print axioms evaluated_prefix_halt
end ShrincsGolfCandidate.M167_2832.Machine.Rv
