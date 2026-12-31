import Alias29Rv
namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
theorem evaluated_ordinary_none {image : Image} {s : MachineState} {i : Instruction}
  (hash : Hash) (fuel : Nat) (hf : fetch image s = some i) (hne : i ≠ .base .ECALL)
  (hs : ordinaryStep s i = none) :
  evalWithAnswerFn hash (Riscv.execute image (fuel + 1) s) =
   { exit := .failure, state := s, cycles := 1, compressions := 0 } := by
 cases i with
 | base j =>
    cases j <;> first | exact absurd rfl hne | simp_all [Riscv.execute, evalWithAnswerFn_pure]
 | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs, evalWithAnswerFn_pure]
 | sraiw rd rs sh => simp [Riscv.execute, hf, hs, evalWithAnswerFn_pure]
#print axioms evaluated_ordinary_none
end ShrincsGolfCandidate.M167_2832.Machine.Rv
