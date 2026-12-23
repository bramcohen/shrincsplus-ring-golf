import ShrincsGolf.Programs

/-! UNTESTED. The verify charge of the honest experiment: the compressions of the direct verify run
on the generated public key and signature when it is reached, and zero after an earlier failure. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_verify_charge_of_reached (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (pk : PublicKey) (signature : Bytes submission.sizes.signature)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk)
    (hs : (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).output =
      some signature) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify =
      (evalWithAnswerFn hash (submission.run .verify (message, pk, signature))).compressions := by
  simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Function.update_apply,
    hk, hs]

theorem Submission.honest_verify_charge_of_keygen_failed (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = none) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify = 0 := by
  simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Function.update_apply, hk]

theorem Submission.honest_verify_charge_of_sign_failed (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (pk : PublicKey)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk)
    (hs : (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).output = none) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify = 0 := by
  simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Function.update_apply,
    hk, hs]

#print axioms Submission.honest_verify_charge_of_reached
end ShrincsGolf
