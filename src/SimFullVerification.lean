import SimVerificationLimits

/-! UNTESTED. Both 2753 verification caps from per-input `SimRun` paths that reach the halting
ECALL. Per input there is an ideal computation and a `SimRun` with step bound `m` and postcondition
`P`; every state it can reach has the halting ECALL (`x5 = 1`), at most 550599 prefix cycles (so 550600
with the final ECALL) and at most 2258 blocks. Acceptance is not required: `SimRun.halt` already
takes the exit from `x10`. The only fuel premise is `m + 1 ≤ CYCLE_LIMIT`. -/

namespace ShrincsGolf
open OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Every verify run is a simulated path reaching the halting ECALL within the 2753 budgets. -/
def Submission.SimHaltPaths (submission : Submission) : Prop :=
  ∀ input : Input submission.sizes .verify,
    ∃ (α : Type) (ideal : OracleComp HashSpec α) (m : Nat)
      (P : MachineState → α → ExecCost → Prop),
      m + 1 ≤ CYCLE_LIMIT ∧
      SimRun (submission.image .verify) (initialState submission .verify input) ideal m P ∧
      ∀ t a c, P t a c → c.steps ≤ m →
        fetch (submission.image .verify) t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
        c.cycles ≤ 550599 ∧ c.blocks ≤ 2258

theorem Submission.simPaths_of_simHaltPaths (submission : Submission)
    (h : submission.SimHaltPaths) : submission.SimPaths 550600 2258 := by
  intro input
  obtain ⟨α, ideal, m, P, hm, hrun, hP⟩ := h input
  refine ⟨α, ideal, fun e _ _ _ => e.cycles ≤ 550600 ∧ e.compressions ≤ 2258, ?_, ?_⟩
  · refine SimRun.halt hrun hm ?_
    intro t a c hp hs
    obtain ⟨hf, h5, hc, hb⟩ := hP t a c hp hs
    exact ⟨hf, h5, by simp only; omega, hb⟩
  · intro e b blks calls hr
    exact hr

theorem Submission.verificationLimits_of_simHaltPaths (submission : Submission)
    (hs : submission.sizes.signature = 2753) (h : submission.SimHaltPaths) :
    submission.VerificationCycles 550600 ∧ submission.VerificationCompressionLimit :=
  ⟨Submission.verificationCycles_of_simPaths submission (Submission.simPaths_of_simHaltPaths submission h),
   Submission.verificationCompression_of_simPaths submission hs
     (Submission.simPaths_of_simHaltPaths submission h)⟩

#print axioms Submission.verificationLimits_of_simHaltPaths
end ShrincsGolf
