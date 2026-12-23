import ShrincsGolf.Programs

/-! UNTESTED. In the honest experiment the keygen charge is exactly the compressions of the direct
keygen run on the same oracle, whether or not keygen returns an output. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_keygen_charge (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .keygen =
      (evalWithAnswerFn hash (submission.run .keygen secretKey)).compressions := by
  rcases hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output with _ | pk <;>
    simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_apply, hk]

#print axioms Submission.honest_keygen_charge
end ShrincsGolf
