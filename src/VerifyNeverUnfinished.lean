import ExecuteUnfinished
import RunPreservesCost
import VerifyBranchTerminates

/-! UNTESTED. Under the certified 2753 verify cycle ceiling the verifier's evaluated `execute`
never ends `.unfinished`, without assuming anything about keygen or signing. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.verify_not_unfinished (submission : Submission) {C : Nat}
    (hs : submission.sizes.signature = 2753)
    (hC : C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE)
    (hv : submission.VerificationCycles C) (hash : Hash)
    (input : Input submission.sizes .verify) :
    (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
      (initialState submission .verify input))).exit ≠ .unfinished := by
  intro hu
  have h1 := Riscv.execute_unfinished_steps_le (submission.image .verify) hash CYCLE_LIMIT
    (initialState submission .verify input) hu
  have h2 := Submission.verifyBranch_terminates submission hs hC hv hash input
  rw [Submission.run_cycles] at h2
  omega

#print axioms Submission.verify_not_unfinished
end ShrincsGolf
