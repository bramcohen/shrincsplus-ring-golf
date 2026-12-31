import Revised
import Residual
import Flex
import PoolCharge
import OneMeasure
namespace Short2755.Primary.Grid.Join.CoverageSplit
open Windows Credit Coverage ShrincsGolfCandidate.CodeW Finset Shared Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
def route (k : ℕ) (t : Choice) : Pth (16*2^k) :=
 (⟨t.u.val % (16*2^k), Nat.mod_lt _ (by positivity)⟩,fun i => t.lf i.castSucc)
variable (k : ℕ) {q : ℕ} (H : Fin q → Choice)
variable (classify : Choice → Option Bool)
end
end Short2755.Primary.Grid.Join.CoverageSplit
