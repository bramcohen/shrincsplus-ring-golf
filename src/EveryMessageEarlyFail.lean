import EveryMessageUniv
import HonestFailKeygen

/-! UNTESTED. If keygen returns no key for this secret key and oracle, the every-message boolean
is `false`. Keygen does not depend on the message, so one concrete message `m0` suffices: its honest
run fails (`honest_of_keygen_failed`), contradicting `every_true_iff`. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.every_false_of_keygen_failed (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (m0 : Message)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = none) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds secretKey) = false := by
  cases h : evalWithAnswerFn hash (submission.everyMessageSucceeds secretKey) with
  | false => rfl
  | true =>
      exfalso
      have h1 := (Submission.every_true_iff submission hash secretKey).1 h m0
      have h2 := (Submission.honest_of_keygen_failed submission hash secretKey m0 hk).1
      exact absurd (h1.symm.trans h2) (by decide)

#print axioms Submission.every_false_of_keygen_failed
end ShrincsGolf
