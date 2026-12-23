import EveryMessageFold

/-! UNTESTED. Under a fixed answer function, `everyMessageSucceeds` evaluates to `true` exactly when
every message's honest experiment succeeds, through membership in `Finset.univ.toList`. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.eval_everyMessageSucceeds (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds secretKey) =
      (Finset.univ : Finset Message).toList.all
        fun m => (evalWithAnswerFn hash (submission.honest secretKey m)).success := by
  rw [Submission.everyMessageSucceeds_eq_loop, Submission.eval_everyLoop]
  simp

theorem Submission.every_true_iff (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds secretKey) = true ↔
      ∀ m : Message, (evalWithAnswerFn hash (submission.honest secretKey m)).success = true := by
  rw [Submission.eval_everyMessageSucceeds, List.all_eq_true]
  simp

#print axioms Submission.every_true_iff
end ShrincsGolf
