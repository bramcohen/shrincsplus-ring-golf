import HonestVerifyCharge
import VerificationCompressionCeiling

/-! UNTESTED. For signature size 2753 the direct `VerificationCompressionLimit` bounds the honest
verify charge by 2258 compressions, including executions where verification is skipped (charge
zero). This is the direct limit applied to the actual honest verify run, not a universal limit
inferred from honest runs. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_verify_charge_le (submission : Submission)
    (hs : submission.sizes.signature = 2753) (hlim : submission.VerificationCompressionLimit)
    (hash : Hash) (secretKey : SecretKey) (message : Message) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify ≤ 2258 := by
  rcases hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output with _ | pk
  · rw [Submission.honest_verify_charge_of_keygen_failed submission hash secretKey message hk]
    exact Nat.zero_le _
  · rcases hg : (evalWithAnswerFn hash
        (submission.run .sign (secretKey, message))).output with _ | signature
    · rw [Submission.honest_verify_charge_of_sign_failed submission hash secretKey message pk hk hg]
      exact Nat.zero_le _
    · rw [Submission.honest_verify_charge_of_reached submission hash secretKey message pk
        signature hk hg]
      exact (Submission.verificationCompressionLimit_iff submission hs).1 hlim hash _

#print axioms Submission.honest_verify_charge_le
end ShrincsGolf
