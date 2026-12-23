import ShrincsGolf.Programs

/-! UNTESTED. The sign charge of the honest experiment: the compressions of the direct sign run
once keygen returned a key, and zero if keygen failed. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_sign_charge_of_reached (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (pk : PublicKey)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign =
      (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).compressions := by
  rcases hs : (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).output with
    _ | signature <;>
    simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_apply, hk, hs]

theorem Submission.honest_sign_charge_of_keygen_failed (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = none) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign = 0 := by
  simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Function.update_apply, hk]

#print axioms Submission.honest_sign_charge_of_reached
end ShrincsGolf
