import Alias29SrVerified
import KeygenRunResult

/-! UNTESTED. The actual evaluated candidate keygen, from `keygenPhysical`: the run succeeds and the
public-key buffer holds the key the keygen plan computes. `keygenPhysical` gives the run output
`some (eval kgPlan)`; `run_keygen_output_eq_some_iff_32` turns that into the exit and a readback at
address 32, given the layout fact `candidate.layout.publicKey = 32` (kept as an explicit premise,
standard layout). This is the keygen half `HonestSuccessReadback` needs. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme

theorem candidate_keygen_readback (hl : candidate.layout.publicKey = 32) (sk : SecretKey)
    (oracle : Hash) :
    (candidate.exec oracle .keygen sk).exit = .success ∧
      Riscv.readBuffer (candidate.exec oracle .keygen sk).state 32 16 =
        evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)) :=
  (Submission.run_keygen_output_eq_some_iff_32 candidate oracle sk _ hl).1
    (keygenPhysical sk oracle).1

#print axioms candidate_keygen_readback
end Alias29.Images.Tree
