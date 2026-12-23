import ShortHonestRead
import HonestKeygenCharge
import HonestSignCharge
import HonestVerifyCharge

/-! UNTESTED. The honest charges read from short runs, for the budget consumer. Keygen charges
whatever the output (`honest_keygen_charge`), so it equals the `ak`-step keygen compressions. Sign
charges the sign run's compressions once keygen produced a key (also when sign returns nothing), so
it equals the `ag`-step compressions, and is zero when keygen has no key. Verify charges the verify
run's compressions when both earlier outputs exist, so it equals the `av`-step compressions, and is
zero when either earlier stage failed. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_keygen_charge_short (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (ak : Nat) (hak : ak ≤ CYCLE_LIMIT)
    (hck : (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
      (initialState submission .keygen secretKey))).cycles < ak) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .keygen =
      (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
        (initialState submission .keygen secretKey))).compressions :=
  (Submission.honest_keygen_charge submission hash secretKey message).trans
    (Submission.run_eq_short submission hash .keygen secretKey ak hak hck).2

theorem Submission.honest_sign_charge_short (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (pk : PublicKey)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk)
    (ag : Nat) (hag : ag ≤ CYCLE_LIMIT)
    (hcg : (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
      (initialState submission .sign (secretKey, message)))).cycles < ag) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign =
      (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
        (initialState submission .sign (secretKey, message)))).compressions :=
  (Submission.honest_sign_charge_of_reached submission hash secretKey message pk hk).trans
    (Submission.run_eq_short submission hash .sign (secretKey, message) ag hag hcg).2

theorem Submission.honest_verify_charge_short (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (pk : PublicKey)
    (signature : Bytes submission.sizes.signature)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk)
    (hs : (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).output =
      some signature)
    (av : Nat) (hav : av ≤ CYCLE_LIMIT)
    (hcv : (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
      (initialState submission .verify (message, pk, signature)))).cycles < av) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .verify =
      (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
        (initialState submission .verify (message, pk, signature)))).compressions :=
  (Submission.honest_verify_charge_of_reached submission hash secretKey message pk signature
    hk hs).trans
    (Submission.run_eq_short submission hash .verify (message, pk, signature) av hav hcv).2

#print axioms Submission.honest_verify_charge_short
end ShrincsGolf
