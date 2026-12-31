import Alias29Sim
namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
theorem execute_pure_ordinary_none {image : Image} {s : MachineState} {i : Instruction}
  (n : Nat) (hf : fetch image s = some i) (hne : i ≠ .base .ECALL)
  (hs : ordinaryStep s i = none) :
  Riscv.execute image (n + 1) s =
   pure { exit := .failure, state := s, cycles := 1, compressions := 0 } := by
 cases i with
 | base j =>
    cases j <;> first | exact absurd rfl hne | simp_all [Riscv.execute]
 | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs]
 | sraiw rd rs sh => simp [Riscv.execute, hf, hs]
end ShrincsGolfCandidate.S2795.Machine.Base
