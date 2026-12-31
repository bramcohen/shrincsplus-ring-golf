import EvaluatedPrefixFailure

/-! UNTESTED. Exact evaluated stability of an immediate fault under extra fuel. Every fault form
(missing instruction, ordinary step that does not run, unsupported ECALL, rejected ECALL) evaluates
to one constant at any positive fuel, so any two positive fuels give the same result. From the
existing evaluated fault facts. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_fetch_none_stable {image : Image} {s : MachineState} (hash : Hash) (n m : Nat)
    (hf : fetch image s = none) :
    evalWithAnswerFn hash (Riscv.execute image (n + 1) s) =
      evalWithAnswerFn hash (Riscv.execute image (m + 1) s) :=
  (evaluated_fetch_none hash n hf).trans (evaluated_fetch_none hash m hf).symm

theorem evaluated_ordinary_none_stable {image : Image} {s : MachineState} {i : Instruction}
    (hash : Hash) (n m : Nat) (hf : fetch image s = some i) (hne : i ≠ .base .ECALL)
    (hs : ordinaryStep s i = none) :
    evalWithAnswerFn hash (Riscv.execute image (n + 1) s) =
      evalWithAnswerFn hash (Riscv.execute image (m + 1) s) :=
  (evaluated_ordinary_none hash n hf hne hs).trans (evaluated_ordinary_none hash m hf hne hs).symm

theorem evaluated_ecall_unsupported_stable {image : Image} {s : MachineState} (hash : Hash)
    (n m : Nat) (hf : fetch image s = some (.base .ECALL))
    (h0 : s.getReg .x5 ≠ 0) (h1 : s.getReg .x5 ≠ 1) :
    evalWithAnswerFn hash (Riscv.execute image (n + 1) s) =
      evalWithAnswerFn hash (Riscv.execute image (m + 1) s) :=
  (evaluated_ecall_unsupported hash n hf h0 h1).trans
    (evaluated_ecall_unsupported hash m hf h0 h1).symm

theorem evaluated_ecall_rejected_stable {image : Image} {s : MachineState} (hash : Hash)
    (n m : Nat) (hf : fetch image s = some (.base .ECALL))
    (h0 : s.getReg .x5 = 0) (hv : hashArgumentsValid s = false) :
    evalWithAnswerFn hash (Riscv.execute image (n + 1) s) =
      evalWithAnswerFn hash (Riscv.execute image (m + 1) s) :=
  (evaluated_ecall_rejected hash n hf h0 hv).trans
    (evaluated_ecall_rejected hash m hf h0 hv).symm

#print axioms evaluated_fetch_none_stable
end ShrincsGolfCandidate.M167_2832.Machine.Rv

-- rss41001
