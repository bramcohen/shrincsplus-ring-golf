import SimFullVerification
import SimRunFetchNone
import SimRunReject

/-! UNTESTED. Simulated halt and fault paths in one family for the 2753 verification limits. Per
input a `SimRun` reaches, at each reachable state, either the halting ECALL (prefix at most 550599
cycles), a missing instruction (prefix at most 550600 cycles, nothing charged), an ordinary step
that does not run, an unsupported ECALL or a rejected ECALL (each at most 550599, one cycle added).
All cases have at most 2258 blocks. Different terminal cases may occur within one family. Acceptance
is not required. -/

namespace ShrincsGolf
open OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def Submission.SimFaultPaths (submission : Submission) : Prop :=
  ∀ input : Input submission.sizes .verify,
    ∃ (α : Type) (ideal : OracleComp HashSpec α) (m : Nat)
      (P : MachineState → α → ExecCost → Prop),
      m + 1 ≤ CYCLE_LIMIT ∧
      SimRun (submission.image .verify) (initialState submission .verify input) ideal m P ∧
      ∀ t a c, P t a c → c.steps ≤ m → c.blocks ≤ 2258 ∧
        ((fetch (submission.image .verify) t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
            c.cycles ≤ 550599) ∨
         (fetch (submission.image .verify) t = none ∧ c.cycles ≤ 550600) ∨
         (∃ i, fetch (submission.image .verify) t = some i ∧ i ≠ .base .ECALL ∧
            ordinaryStep t i = none ∧ c.cycles ≤ 550599) ∨
         (fetch (submission.image .verify) t = some (.base .ECALL) ∧ t.getReg .x5 ≠ 0#64 ∧
            t.getReg .x5 ≠ 1#64 ∧ c.cycles ≤ 550599) ∨
         (fetch (submission.image .verify) t = some (.base .ECALL) ∧ t.getReg .x5 = 0#64 ∧
            hashArgumentsValid t = false ∧ c.cycles ≤ 550599))

theorem Submission.simPaths_of_simFaultPaths (submission : Submission)
    (h : submission.SimFaultPaths) : submission.SimPaths 550600 2258 := by
  intro input
  obtain ⟨α, ideal, m, P, hm, hrun, hP⟩ := h input
  refine ⟨α, ideal, fun e _ _ _ => e.cycles ≤ 550600 ∧ e.compressions ≤ 2258, ?_, ?_⟩
  · refine SimRun.terminal hrun hm ?_
    intro t a c hp hs
    obtain ⟨hb, hcase⟩ := hP t a c hp hs
    rcases hcase with ⟨hf, h5, hc⟩ | ⟨hf, hc⟩ | ⟨i, hf, hne, hn, hc⟩ | ⟨hf, h0, h1, hc⟩ |
        ⟨hf, h0, hv, hc⟩
    · refine ⟨{ exit := (if t.getReg .x10 = 0 then Exit.success else Exit.failure), state := t,
          cycles := 1, compressions := 0 : Execution }, fun n => execute_halt n hf h5, ?_⟩
      refine ⟨?_, ?_⟩ <;> simp [Execution.charge] <;> omega
    · refine ⟨{ exit := .failure, state := t, cycles := 0, compressions := 0 },
        fun n => by simp [Riscv.execute, hf], ?_⟩
      refine ⟨?_, ?_⟩ <;> simp [Execution.charge] <;> omega
    · refine ⟨{ exit := .failure, state := t, cycles := 1, compressions := 0 },
        fun n => execute_pure_ordinary_none n hf hne hn, ?_⟩
      refine ⟨?_, ?_⟩ <;> simp [Execution.charge] <;> omega
    · refine ⟨{ exit := .failure, state := t, cycles := 1, compressions := 0 },
        fun n => by simp [Riscv.execute, hf, h0, h1], ?_⟩
      refine ⟨?_, ?_⟩ <;> simp [Execution.charge] <;> omega
    · have h1 : t.getReg .x5 ≠ 1#64 := by rw [h0]; decide
      refine ⟨{ exit := .failure, state := t, cycles := 1, compressions := 0 },
        fun n => by simp [Riscv.execute, hf, h0, hv, h1], ?_⟩
      refine ⟨?_, ?_⟩ <;> simp [Execution.charge] <;> omega
  · intro e b blks calls hr
    exact hr

theorem Submission.verificationLimits_of_simFaultPaths (submission : Submission)
    (hs : submission.sizes.signature = 2753) (h : submission.SimFaultPaths) :
    submission.VerificationCycles 550600 ∧ submission.VerificationCompressionLimit :=
  ⟨Submission.verificationCycles_of_simPaths submission
      (Submission.simPaths_of_simFaultPaths submission h),
   Submission.verificationCompression_of_simPaths submission hs
      (Submission.simPaths_of_simFaultPaths submission h)⟩

#print axioms Submission.verificationLimits_of_simFaultPaths
end ShrincsGolf
