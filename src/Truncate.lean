import Pulse
import Signal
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
def cut (x : Phys) (v : Path) : Tape :=
 fun n => if n < 42 ∧ touch (edge v n) (edge (liftPath x) n) then some (edge v n) else none
def cutStart (x : Phys) (v : Path) := decide (v.1.val%16=x.1.val)
def bucket (x : Phys) (w : Path) (v : Path) := cutStart x v = cutStart x w ∧ cut x v = cut x w
def headPattern (x : Phys) (w : Path) := pattern x (cutStart x w) (cut x w)
end
end Short2755.Primary.Trio.Track
