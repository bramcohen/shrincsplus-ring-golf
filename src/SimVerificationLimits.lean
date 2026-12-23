import ExecSimCap
import VerificationExecCeilings

/-! UNTESTED. Both verification limits at 2753 from simulated verify paths, charged instructions
included. For every input the verify execution at the cycle limit simulates some ideal computation
with some terminal relation `R`, and `R` caps cycles by `C` and compressions by 2258 for every
return value, rejection included. `ExecSim.cycles_le` and `compressions_le` then give the evaluated
bounds and the existing `_iff_execute` lemmas turn them into the limits. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.S2795.Machine.Base

/-- Every verify run simulates an ideal whose terminal relation caps cycles and compressions. -/
def Submission.SimPaths (submission : Submission) (C K : Nat) : Prop :=
  ∀ input : Input submission.sizes .verify,
    ∃ (β : Type) (ideal : OracleComp HashSpec β) (R : Riscv.Execution → β → Nat → Nat → Prop),
      ExecSim R (Riscv.execute (submission.image .verify) CYCLE_LIMIT
        (initialState submission .verify input)) ideal ∧
      ∀ e b blks calls, R e b blks calls → e.cycles ≤ C ∧ e.compressions ≤ K

theorem Submission.verificationCycles_of_simPaths (submission : Submission) {C K : Nat}
    (h : submission.SimPaths C K) : submission.VerificationCycles C := by
  rw [Submission.verificationCycles_iff_execute]
  unfold Submission.SimPaths at h
  intro hash input
  obtain ⟨β, ideal, R, hs, hR⟩ := h input
  exact hs.cycles_le (fun e b blks calls hr => (hR e b blks calls hr).1) hash

theorem Submission.verificationCompression_of_simPaths (submission : Submission)
    (hs : submission.sizes.signature = 2753) {C : Nat} (h : submission.SimPaths C 2258) :
    submission.VerificationCompressionLimit := by
  rw [Submission.verificationCompressionLimit_iff_execute submission hs]
  unfold Submission.SimPaths at h
  intro hash input
  obtain ⟨β, ideal, R, hsim, hR⟩ := h input
  exact hsim.compressions_le (fun e b blks calls hr => (hR e b blks calls hr).2) hash

#print axioms Submission.verificationCycles_of_simPaths
end ShrincsGolf
