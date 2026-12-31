import Alias29Rv
import EvaluatedFetchNone
import EvaluatedEcallFailure
import EvaluatedOrdinaryFailure

/-! UNTESTED. Prefix-to-failure budget. A `Steps` prefix of `k` ordinary instructions costing `c`
cycles, followed at the next state `t` by an immediate fault, evaluates at fuel beyond the prefix to
a failure at `t` with exactly the prefix cycles plus at most one: none for a missing instruction,
one for an ordinary step that does not run, and one for an unsupported or rejected ECALL. The prefix
has no compressions, so none are charged in any case. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_prefix_fetch_none {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) (hash : Hash) (fuel : Nat) (hf : fetch image t = none) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1 + k) s) =
      { exit := .failure, state := t, cycles := c, compressions := 0 } := by
  rw [Steps.execute h (fuel + 1), evalWithAnswerFn_map, evaluated_fetch_none hash fuel hf]
  simp [Execution.charge]

theorem evaluated_prefix_ordinary_none {image : Image} {s t : MachineState} {k c : Nat}
    {i : Instruction} (h : Steps image s k c t) (hash : Hash) (fuel : Nat)
    (hf : fetch image t = some i) (hne : i ≠ .base .ECALL) (hs : ordinaryStep t i = none) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1 + k) s) =
      { exit := .failure, state := t, cycles := c + 1, compressions := 0 } := by
  rw [Steps.execute h (fuel + 1), evalWithAnswerFn_map,
    evaluated_ordinary_none hash fuel hf hne hs]
  simp [Execution.charge]

theorem evaluated_prefix_ecall_unsupported {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) (hash : Hash) (fuel : Nat)
    (hf : fetch image t = some (.base .ECALL)) (h0 : t.getReg .x5 ≠ 0)
    (h1 : t.getReg .x5 ≠ 1) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1 + k) s) =
      { exit := .failure, state := t, cycles := c + 1, compressions := 0 } := by
  rw [Steps.execute h (fuel + 1), evalWithAnswerFn_map,
    evaluated_ecall_unsupported hash fuel hf h0 h1]
  simp [Execution.charge]

theorem evaluated_prefix_ecall_rejected {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) (hash : Hash) (fuel : Nat)
    (hf : fetch image t = some (.base .ECALL)) (h0 : t.getReg .x5 = 0)
    (hv : hashArgumentsValid t = false) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1 + k) s) =
      { exit := .failure, state := t, cycles := c + 1, compressions := 0 } := by
  rw [Steps.execute h (fuel + 1), evalWithAnswerFn_map,
    evaluated_ecall_rejected hash fuel hf h0 hv]
  simp [Execution.charge]

#print axioms evaluated_prefix_fetch_none
end ShrincsGolfCandidate.M167_2832.Machine.Rv

-- rss41001
