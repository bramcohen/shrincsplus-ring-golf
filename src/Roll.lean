import Advance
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
attribute [local irreducible] edge Joint.read wire lowPos lastBit
def strip (v x : Path) (limit : ℕ) : Tape :=
 fun n => if n<limit ∧ touch (edge v n) (edge x n) then some (edge v n) else none
def roll (v x : Path) (limit : ℕ) (prev : Option ℕ) (m : ℕ) : ℕ → ℚ
 | 0 => 1
 | k+1 =>
   if m<limit ∧ touch (edge v m) (edge x m) then
    localCost v x prev m * (boost v x m * roll v x limit (some m) (m+1) k)
   else roll v x limit prev (m+1) k
end
end Short2755.Primary.Trio.Track
