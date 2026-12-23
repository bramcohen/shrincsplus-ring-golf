import Alias29Sim

/-! UNTESTED. The evaluated halting ECALL: at positive fuel on an ECALL with `x5 = 1`, the
evaluated `execute` returns the state unchanged, one cycle, no compressions, and exits `.success`
when `x10 = 0` and `.failure` otherwise. From `execute_halt`; no oracle is queried. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_halt {image : Image} {s : MachineState} (hash : Hash) (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1) s) =
      { exit := if s.getReg .x10 = 0 then .success else .failure, state := s, cycles := 1,
        compressions := 0 } := by
  rw [execute_halt fuel hf ht0, evalWithAnswerFn_pure]

theorem evaluated_halt_success {image : Image} {s : MachineState} (hash : Hash) (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64)
    (hx : s.getReg .x10 = 0#64) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1) s) =
      { exit := .success, state := s, cycles := 1, compressions := 0 } := by
  rw [evaluated_halt hash fuel hf ht0, if_pos hx]

theorem evaluated_halt_failure {image : Image} {s : MachineState} (hash : Hash) (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64)
    (hx : s.getReg .x10 ≠ 0#64) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1) s) =
      { exit := .failure, state := s, cycles := 1, compressions := 0 } := by
  rw [evaluated_halt hash fuel hf ht0, if_neg hx]

#print axioms evaluated_halt
end ShrincsGolfCandidate.S2795.Machine.Base
