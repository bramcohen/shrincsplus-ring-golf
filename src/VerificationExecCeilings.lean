import RunPreservesCost
import ShrincsGolf.Statements
namespace ShrincsGolf
open OracleComp
theorem Submission.verificationCycles_iff_execute (submission : Submission) (C : Nat) :
  submission.VerificationCycles C ↔
   ∀ (hash : Hash) (input : Input submission.sizes .verify),
     (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
       (initialState submission .verify input))).cycles ≤ C := by
 unfold Submission.VerificationCycles
 simp only [Submission.run_cycles]
#print axioms Submission.verificationCycles_iff_execute
end ShrincsGolf
