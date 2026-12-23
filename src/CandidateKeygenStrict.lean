import Alias29SrVerified
import KeygenCyclesStrict

/-! UNTESTED. The candidate's keygen terminates strictly inside the cycle limit for every secret
key and every hash: the verified `keygenPhysical` gives `cycles ≤ Cycles.keygen` universally, and
`keygen_cycles_lt` puts that below `CYCLE_LIMIT`. This is the keygen cycle premise of
`Submission.termination_of_execute` for the candidate, after `run_cycles`. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv OracleComp

theorem candidate_keygen_cycles_lt (sk : SecretKey) (oracle : Hash) :
    (evalWithAnswerFn oracle (candidate.run .keygen sk)).cycles < CYCLE_LIMIT := by
  obtain ⟨_, _, _, _, _, _, lim⟩ := keygenPhysical sk oracle
  exact lt_of_le_of_lt lim Pk.keygen_cycles_lt

#print axioms candidate_keygen_cycles_lt
end Alias29.Images.Tree
