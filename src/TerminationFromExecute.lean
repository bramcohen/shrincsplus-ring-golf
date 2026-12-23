import RunPreservesCost
import TerminationCases

/-! UNTESTED. `Submission.Termination` from execution-level strict bounds for keygen and signing
plus the certified verify cycle ceiling for signature size 2753. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.termination_of_execute (submission : Submission) {C : Nat}
    (hs : submission.sizes.signature = 2753)
    (hC : C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE)
    (hv : submission.VerificationCycles C)
    (hk : ∀ (hash : Hash) (input : Input submission.sizes .keygen),
      (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) CYCLE_LIMIT
        (initialState submission .keygen input))).cycles < CYCLE_LIMIT)
    (hg : ∀ (hash : Hash) (input : Input submission.sizes .sign),
      (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) CYCLE_LIMIT
        (initialState submission .sign input))).cycles < CYCLE_LIMIT) :
    submission.Termination :=
  Submission.termination_of_cycle_ceiling submission hs hC hv
    (fun hash input => by rw [Submission.run_cycles]; exact hk hash input)
    (fun hash input => by rw [Submission.run_cycles]; exact hg hash input)

#print axioms Submission.termination_of_execute
end ShrincsGolf
