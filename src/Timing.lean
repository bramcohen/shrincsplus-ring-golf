import Departure
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit
theorem edgeChild (v : Path) (n : ℕ) (h : n+1 ≤44) :
  child (edge v n) = Joint.read v (n+1)%2049 := by
 rw [child,edge]
 change (2*(Joint.read v n%2049)+Joint.read v (n+1)%2)%2049 = _
 rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,←readNext v n h]
end
end Short2755.Primary.Trio.Track
