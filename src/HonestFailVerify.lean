import ShrincsGolf.Programs

/-! UNTESTED. The honest experiment when keygen and sign succeed but the direct verify rejects
(returns no output): the experiment fails and all three programs keep their charges. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_of_verify_failed (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (pk : PublicKey)
    (signature : Bytes submission.sizes.signature)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk)
    (hs : (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).output =
      some signature)
    (hv : (evalWithAnswerFn hash (submission.run .verify (message, pk, signature))).output = none) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).success = false ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .keygen =
      (evalWithAnswerFn hash (submission.run .keygen secretKey)).compressions ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign =
      (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).compressions ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify =
      (evalWithAnswerFn hash (submission.run .verify (message, pk, signature))).compressions := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_apply, hk, hs, hv]

#print axioms Submission.honest_of_verify_failed
end ShrincsGolf
