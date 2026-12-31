import RetryPrefixLoop2752
import RefreshFrame2752
import RefreshWire2752
import FreshRetryRows
import Uniform2752Loop
import Uniform2752DigestRates
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream
def job {Out : Type} (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)) :
    Job Digest.Place Out where
 select := Digest.select mark
 visit := visit
section
variable {Out : Type} (s : MachineState) (m : Message) (D : Finset Query)
 (mark : Digest.Mark)
 (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
variable {s m D mark visit}
end
end
end Uniform2752.GiveUp
