import EvaluatedPrefixFailure
import StepsVerificationPaths

/-! UNTESTED. The fault counterpart of `StepsVerificationPaths`. If every verify run is a hash-free
`Steps` prefix and then an immediate fault, the cycle limit holds when the fault total fits the
bound, with no compressions charged: a missing instruction costs the prefix cycles exactly, which
may equal the bound (the exact cycle cap), and an ordinary step that does not run, an unsupported
ECALL or a rejected ECALL costs one more cycle. Fuel is sufficient since `bound < CYCLE_LIMIT` and
every step costs at least one cycle. -/

namespace ShrincsGolf
open OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Every verify run is a hash-free prefix then an immediate fault within `bound` cycles. -/
def Submission.FaultPaths (submission : Submission) (bound : Nat) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    ∃ (k c : Nat) (t : MachineState),
      Steps (submission.image .verify) (initialState submission .verify input) k c t ∧
      ((fetch (submission.image .verify) t = none ∧ c ≤ bound) ∨
       (∃ i, fetch (submission.image .verify) t = some i ∧ i ≠ .base .ECALL ∧
          ordinaryStep t i = none ∧ c + 1 ≤ bound) ∨
       (fetch (submission.image .verify) t = some (.base .ECALL) ∧ t.getReg .x5 ≠ 0 ∧
          t.getReg .x5 ≠ 1 ∧ c + 1 ≤ bound) ∨
       (fetch (submission.image .verify) t = some (.base .ECALL) ∧ t.getReg .x5 = 0 ∧
          hashArgumentsValid t = false ∧ c + 1 ≤ bound))

theorem Submission.faultPaths_result (submission : Submission) {bound : Nat}
    (hb : bound < CYCLE_LIMIT) (h : submission.FaultPaths bound) (hash : Hash)
    (input : Input submission.sizes .verify) :
    (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
      (initialState submission .verify input))).cycles ≤ bound ∧
    (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
      (initialState submission .verify input))).compressions = 0 := by
  obtain ⟨k, c, t, hs, hcase⟩ := h hash input
  have hk := Steps.le_cycles hs
  rcases hcase with ⟨hf, hc⟩ | ⟨i, hf, hne, hn, hc⟩ | ⟨hf, h0, h1, hc⟩ | ⟨hf, h0, hv, hc⟩
  · have e := evaluated_prefix_fetch_none hs hash (CYCLE_LIMIT - 1 - k) hf
    rw [show CYCLE_LIMIT - 1 - k + 1 + k = CYCLE_LIMIT by omega] at e
    rw [e]; exact ⟨hc, rfl⟩
  · have e := evaluated_prefix_ordinary_none hs hash (CYCLE_LIMIT - 1 - k) hf hne hn
    rw [show CYCLE_LIMIT - 1 - k + 1 + k = CYCLE_LIMIT by omega] at e
    rw [e]; exact ⟨hc, rfl⟩
  · have e := evaluated_prefix_ecall_unsupported hs hash (CYCLE_LIMIT - 1 - k) hf h0 h1
    rw [show CYCLE_LIMIT - 1 - k + 1 + k = CYCLE_LIMIT by omega] at e
    rw [e]; exact ⟨hc, rfl⟩
  · have e := evaluated_prefix_ecall_rejected hs hash (CYCLE_LIMIT - 1 - k) hf h0 hv
    rw [show CYCLE_LIMIT - 1 - k + 1 + k = CYCLE_LIMIT by omega] at e
    rw [e]; exact ⟨hc, rfl⟩

theorem Submission.verificationCycles_of_faultPaths (submission : Submission) {C : Nat}
    (hC : C < CYCLE_LIMIT) (h : submission.FaultPaths C) : submission.VerificationCycles C := by
  rw [Submission.verificationCycles_iff_execute]
  intro hash input
  exact (Submission.faultPaths_result submission hC h hash input).1

#print axioms Submission.verificationCycles_of_faultPaths
end ShrincsGolf
