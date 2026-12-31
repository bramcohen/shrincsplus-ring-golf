import WrapRates
import Cohort
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] edge Joint.read wire lowPos lastBit
def physicalRate (x : Phys) (e : Path → Prop) : Rate :=
 (umean Path (fun v => if e v ∧ ¬alignedBit x (lastBit (liftPath x)) v then 1 else 0),
  umean Path (fun v => if e v ∧ alignedBit x (lastBit (liftPath x)) v then 1 else 0))
end
end Short2755.Primary.Trio.Track
