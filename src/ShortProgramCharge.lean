import ShortHonestCharge
import CompressionBudgetCases

/-! UNTESTED. The honest charge of the two budgeted programs in one program-indexed form, for
`CompressionBudgetCases`. `shortCharge` is the compressions of the short keygen run for `.keygen`,
of the short sign run for `.sign`, and 0 for `.verify` (unbudgeted). The honest charge equals it
for keygen always, and for sign when keygen produced a key; when keygen has no key the sign charge
is 0. -/

namespace ShrincsGolf
open OracleComp

/-- Compressions of the short run of one program, with fuels `ak` (keygen) and `ag` (sign). -/
noncomputable def Submission.shortCharge (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (ak ag : Nat) : Program → Nat
  | .keygen => (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
      (initialState submission .keygen secretKey))).compressions
  | .sign => (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
      (initialState submission .sign (secretKey, message)))).compressions
  | .verify => 0

theorem Submission.honest_charge_keygen_short' (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (ak ag : Nat) (hak : ak ≤ CYCLE_LIMIT)
    (hck : (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
      (initialState submission .keygen secretKey))).cycles < ak) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .keygen =
      submission.shortCharge hash secretKey message ak ag .keygen :=
  Submission.honest_keygen_charge_short submission hash secretKey message ak hak hck

theorem Submission.honest_charge_sign_short' (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (ak ag : Nat) (pk : PublicKey)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk)
    (hag : ag ≤ CYCLE_LIMIT)
    (hcg : (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
      (initialState submission .sign (secretKey, message)))).cycles < ag) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign =
      submission.shortCharge hash secretKey message ak ag .sign :=
  Submission.honest_sign_charge_short submission hash secretKey message pk hk ag hag hcg

theorem Submission.honest_charge_sign_zero' (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) (ak ag : Nat)
    (hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = none) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).compressions .sign = 0 :=
  Submission.honest_sign_charge_of_keygen_failed submission hash secretKey message hk

#print axioms Submission.honest_charge_sign_short'
end ShrincsGolf
