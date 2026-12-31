import EveryMessageLoop
namespace ShrincsGolf
open OracleComp
theorem Submission.eval_everyLoop (submission : Submission) (hash : Hash)
  (secretKey : SecretKey) :
  ∀ (l : List Message) (init : Bool),
    evalWithAnswerFn hash (submission.everyLoop secretKey l init) =
     (init && l.all fun m => (evalWithAnswerFn hash (submission.honest secretKey m)).success) := by
 intro l
 induction l with
 | nil =>
    intro init
    simp [Submission.everyLoop_nil, evalWithAnswerFn_pure]
 | cons m l ih =>
    intro init
    rw [Submission.everyLoop_cons, evalWithAnswerFn_bind, ih]
    simp [Bool.and_assoc]
#print axioms Submission.eval_everyLoop
end ShrincsGolf
