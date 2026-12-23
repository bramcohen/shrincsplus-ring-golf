import ShrincsGolf.Programs

/-! UNTESTED. The honest experiment when keygen succeeds but sign returns no signature: it fails,
keygen and sign keep their charges, and the skipped verify stage costs zero. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_of_sign_failed (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (pk : PublicKey)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk)
    (hs : (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).output = none) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).success = false ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .keygen =
      (evalWithAnswerFn hash (submission.run .keygen secretKey)).compressions ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign =
      (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).compressions ∧
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_apply, hk, hs]

#print axioms Submission.honest_of_sign_failed
end ShrincsGolf
