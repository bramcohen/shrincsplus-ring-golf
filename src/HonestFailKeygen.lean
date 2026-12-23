import ShrincsGolf.Programs

/-! UNTESTED. The honest experiment when keygen returns no key: it fails, keygen keeps its charge
(`honest_keygen_charge`), and the skipped sign and verify stages cost zero. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_of_keygen_failed (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = none) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).success = false ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .keygen =
      (evalWithAnswerFn hash (submission.run .keygen secretKey)).compressions ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign = 0 ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_apply, hk]

#print axioms Submission.honest_of_keygen_failed
end ShrincsGolf
