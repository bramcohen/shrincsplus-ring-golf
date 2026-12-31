import TrioJointEvent
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def finish (s : ℕ) : List Mark → ℕ
 | [] => s
 | t::ts => finish t.after ts
end
end Short2755.Primary.Trio.Joint
