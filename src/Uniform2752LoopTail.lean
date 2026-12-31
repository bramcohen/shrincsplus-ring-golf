import Uniform2752Loop
import HonestRetryBound
import HonestSaltHistory
import HonestSaltQueries
namespace Uniform2752.Loop
open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist Alias29.Contest Alias29.SignRetry
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] msg
variable {Pl Out : Type}
def VisitReads (J : Job Pl Out) (s : MachineState) (fuel : ℕ) (h : Hash) : Prop :=
 ∀ n < fuel, ∀ a pl,
   ∀ q ∈ footprint (liftM (J.visit (nonce (SaltWire.start (h (SaltWire.seed s))) fuel n) a pl) :
       OracleComp World _),
     q ∈ Set.range (SaltWire.message s) → ∃ i < fuel - n, q = SaltWire.index s h i
end
end Uniform2752.Loop
