import ShrincsGolf.Programs
namespace ShrincsGolf.Riscv
open OracleComp RiscvZkvm.Rv64
theorem evaluated_ecall_unsupported {image : Image} {s : MachineState} (hash : Hash)
  (fuel : Nat) (hf : fetch image s = some (.base .ECALL))
  (h0 : s.getReg .x5 ≠ 0) (h1 : s.getReg .x5 ≠ 1) :
  evalWithAnswerFn hash (execute image (fuel + 1) s) =
   { exit := .failure, state := s, cycles := 1, compressions := 0 } := by
 have h0' : s.getReg .x5 ≠ 0#64 := h0
 have h1' : s.getReg .x5 ≠ 1#64 := h1
 simp [execute, hf, h0', h1', evalWithAnswerFn_pure]
theorem evaluated_ecall_rejected {image : Image} {s : MachineState} (hash : Hash)
  (fuel : Nat) (hf : fetch image s = some (.base .ECALL))
  (h0 : s.getReg .x5 = 0) (hv : hashArgumentsValid s = false) :
  evalWithAnswerFn hash (execute image (fuel + 1) s) =
   { exit := .failure, state := s, cycles := 1, compressions := 0 } := by
 have h0' : s.getReg .x5 = 0#64 := h0
 have h1' : s.getReg .x5 ≠ 1#64 := by rw [h0']; decide
 simp [execute, hf, h0', hv, h1', evalWithAnswerFn_pure]
#print axioms evaluated_ecall_unsupported
end ShrincsGolf.Riscv
