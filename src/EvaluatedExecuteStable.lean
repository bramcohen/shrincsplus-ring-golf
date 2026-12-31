import Alias29Rv
import EvaluatedEcallFailure
import EvaluatedFetchNone
import EvaluatedOrdinaryFailure
import ExecutionChargeAlgebra
import ExecutionChargeBounds
import EvaluatedExecuteZero
import EvaluatedHashStep
import EvaluatedHalt
import EvaluatedOrdinaryStep

/-! UNTESTED. Extra-fuel stability of the evaluated `execute`: once the result at some fuel is not
`unfinished` (success or failure), any larger fuel gives exactly the same result. Induction on
fuel, one case per branch of `execute`: no instruction, a valid hash query (tail by induction),
the halting ECALL, a rejected or unsupported ECALL, and an ordinary step that fails or runs (tail by
induction). Each branch uses the one-step evaluated equations; `Execution.charge_exit` carries the
terminal hypothesis to the tail. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base

theorem evaluated_execute_stable (image : Image) (hash : Hash) :
    ∀ (fuel : Nat) (s : MachineState) (extra : Nat),
      (evalWithAnswerFn hash (Riscv.execute image fuel s)).exit ≠ .unfinished →
      evalWithAnswerFn hash (Riscv.execute image (fuel + extra) s) =
        evalWithAnswerFn hash (Riscv.execute image fuel s) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
      intro s extra h
      rw [evaluated_execute_zero] at h
      exact absurd rfl h
  | succ n ih =>
      intro s extra h
      rw [show n + 1 + extra = (n + extra) + 1 by omega]
      rcases hf : fetch image s with _ | i
      · rw [evaluated_fetch_none hash (n + extra) hf, evaluated_fetch_none hash n hf]
      · rcases Classical.em (i = .base .ECALL) with hE | hE
        · subst hE
          by_cases h0 : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
          · have h' : (evalWithAnswerFn hash
                (Riscv.execute image n (writeHash s (hash (hashInput s))))).exit ≠ .unfinished := by
              rw [evaluated_hash_step hash n hf h0.1 h0.2, Execution.charge_exit] at h
              exact h
            rw [evaluated_hash_step hash (n + extra) hf h0.1 h0.2,
              evaluated_hash_step hash n hf h0.1 h0.2, ih _ extra h']
          · by_cases h1 : s.getReg .x5 = 1#64
            · rw [evaluated_halt hash (n + extra) hf h1, evaluated_halt hash n hf h1]
            · by_cases h0' : s.getReg .x5 = 0
              · have hv : hashArgumentsValid s = false := by
                  cases hvv : hashArgumentsValid s
                  · rfl
                  · exact absurd ⟨h0', hvv⟩ h0
                rw [evaluated_ecall_rejected hash (n + extra) hf h0' hv,
                  evaluated_ecall_rejected hash n hf h0' hv]
              · rw [evaluated_ecall_unsupported hash (n + extra) hf h0' h1,
                  evaluated_ecall_unsupported hash n hf h0' h1]
        · rcases hs : ordinaryStep s i with _ | t
          · rw [evaluated_ordinary_none hash (n + extra) hf hE hs,
              evaluated_ordinary_none hash n hf hE hs]
          · have h' : (evalWithAnswerFn hash (Riscv.execute image n t)).exit ≠ .unfinished := by
              rw [evaluated_ordinary_step hash n hf hs, Execution.charge_exit] at h
              exact h
            rw [evaluated_ordinary_step hash (n + extra) hf hs,
              evaluated_ordinary_step hash n hf hs, ih t extra h']

#print axioms evaluated_execute_stable
end ShrincsGolfCandidate.M167_2832.Machine.Rv
