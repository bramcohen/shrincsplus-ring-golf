import TrioGrouped
import AliasPaid
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit echo
def sameParent (x : Phys) (v : Path) (n : ℕ) :=
 (edge v n).1=(edge (liftPath x) n).1
def active (x : Phys) (v : Path) (s : ℕ) : Prop :=
 if s<14 then sameParent x v (offset s) else alignedBit x (lastBit (liftPath x)) v
end
end Short2755.Primary.Trio.Track.Block
