import EvaluatedPrefixHalt
import InstructionCyclesPositive
import VerificationExecCeilings
namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
theorem Steps.le_cycles {image : Image} {s t : MachineState} {k c : Nat}
  (h : Steps image s k c t) : k ≤ c := by
 induction h with
 | refl => exact Nat.le_refl _
 | @step s t u i k c hf hs _ ih =>
     have := instructionCycles_pos i
     omega
end ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace ShrincsGolf
open OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.M167_2832.Machine.Rv
end ShrincsGolf
