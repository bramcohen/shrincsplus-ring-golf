import Roll
import TrioPath
import RootPrefixGeometry
import Mathlib
import RootJoint
import TrioKnots
import RootDecode
import ByOwner
import WrapBound
import WrapPhysical
import Truncate
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll
def truncated (x : Phys) (v : Path) (limit : ℕ) :=
 pattern x (cutStart x v) (strip v (liftPath x) limit)
def startMass (x : Phys) (v : Path) : ℚ :=
 if cutStart x v then 1/16 else 15/16
def rolled (x : Phys) (v : Path) (limit : ℕ) :=
 startMass x v * roll v (liftPath x) limit none 0 44
end
end Short2755.Primary.Trio.Track
