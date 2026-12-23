import Alias29SrVerified
import HonestKeygenCharge

/-! UNTESTED. The honest keygen charge of the candidate is the keygen plan's compression blocks:
for every oracle and message, `(honest sk m).compressions .keygen = compBlocks oracle (kgPlan
(publicTree sk))`, from `honest_keygen_charge` and `keygenPhysical`. No keygen success is needed. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme

theorem candidate_honest_keygen_charge (sk : SecretKey) (oracle : Hash) (m : Message) :
    (evalWithAnswerFn oracle (candidate.honest sk m)).compressions .keygen =
      compBlocks oracle (Pk.kgPlan (publicTree sk)) :=
  (Submission.honest_keygen_charge candidate oracle sk m).trans (keygenPhysical sk oracle).2.1

#print axioms candidate_honest_keygen_charge
end Alias29.Images.Tree
