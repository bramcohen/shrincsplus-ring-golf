import EvaluatedExecuteStable
import ExecutionChargeAlgebra

/-! UNTESTED. Splitting the evaluated `execute` at `a + b` steps. If the first `a` steps end
terminally the result is that result (extra fuel changes nothing); if they end `unfinished`, the
run resumes for `b` steps from the state reached and the prefix cycles and compressions are added.
`resume` is that rule; charging commutes with it, which closes the hash and ordinary cases of the
induction on `a`. Terminal cases reduce to `resume` leaving a result with exit not unfinished. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base

/-- Resume a run that stopped unfinished with `F` from its state, adding its charges. -/
def resume (F : MachineState → Execution) (Y : Execution) : Execution :=
  if Y.exit = .unfinished then (F Y.state).charge Y.cycles Y.compressions else Y

theorem resume_of_ne (F : MachineState → Execution) (Y : Execution) (h : Y.exit ≠ .unfinished) :
    resume F Y = Y := by
  simp [resume, h]

theorem resume_charge (F : MachineState → Execution) (Y : Execution) (c k : Nat) :
    resume F (Y.charge c k) = (resume F Y).charge c k := by
  by_cases hu : Y.exit = .unfinished
  · have hu' : (Y.charge c k).exit = .unfinished := hu
    simp only [resume, hu', hu, if_true]
    rw [Execution.charge_charge]
    rfl
  · have hu' : ¬ (Y.charge c k).exit = .unfinished := hu
    simp only [resume, hu', hu, if_false]

theorem evaluated_execute_split (image : Image) (hash : Hash) :
    ∀ (a : Nat) (s : MachineState) (b : Nat),
      evalWithAnswerFn hash (Riscv.execute image (a + b) s) =
        resume (fun u => evalWithAnswerFn hash (Riscv.execute image b u))
          (evalWithAnswerFn hash (Riscv.execute image a s)) := by
  intro a
  induction a with
  | zero =>
      intro s b
      rw [Nat.zero_add, evaluated_execute_zero]
      simp [resume, Execution.charge_zero]
  | succ n ih =>
      intro s b
      rw [show n + 1 + b = (n + b) + 1 by omega]
      rcases hf : fetch image s with _ | i
      · rw [evaluated_fetch_none hash (n + b) hf, evaluated_fetch_none hash n hf]
        exact (resume_of_ne _ _ (by simp)).symm
      · rcases Classical.em (i = .base .ECALL) with hE | hE
        · subst hE
          by_cases h0 : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
          · rw [evaluated_hash_step hash (n + b) hf h0.1 h0.2,
              evaluated_hash_step hash n hf h0.1 h0.2,
              ih (writeHash s (hash (hashInput s))) b]
            exact (resume_charge _ _ _ _).symm
          · by_cases h1 : s.getReg .x5 = 1#64
            · rw [evaluated_halt hash (n + b) hf h1, evaluated_halt hash n hf h1]
              exact (resume_of_ne _ _ (by split <;> simp)).symm
            · by_cases h0' : s.getReg .x5 = 0
              · have hv : hashArgumentsValid s = false := by
                  cases hvv : hashArgumentsValid s
                  · rfl
                  · exact absurd ⟨h0', hvv⟩ h0
                rw [evaluated_ecall_rejected hash (n + b) hf h0' hv,
                  evaluated_ecall_rejected hash n hf h0' hv]
                exact (resume_of_ne _ _ (by simp)).symm
              · rw [evaluated_ecall_unsupported hash (n + b) hf h0' h1,
                  evaluated_ecall_unsupported hash n hf h0' h1]
                exact (resume_of_ne _ _ (by simp)).symm
        · rcases hs : ordinaryStep s i with _ | t
          · rw [evaluated_ordinary_none hash (n + b) hf hE hs,
              evaluated_ordinary_none hash n hf hE hs]
            exact (resume_of_ne _ _ (by simp)).symm
          · rw [evaluated_ordinary_step hash (n + b) hf hs,
              evaluated_ordinary_step hash n hf hs, ih t b]
            exact (resume_charge _ _ _ _).symm

#print axioms evaluated_execute_split
end ShrincsGolfCandidate.M167_2832.Machine.Rv

-- rss41001
