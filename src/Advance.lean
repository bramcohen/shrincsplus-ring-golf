import BlockCost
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
def gapPrice (s : ℕ) : Option ℕ → ℚ
 | none => dormant s / 1024
 | some n => ordinaryPrice (stage n) s / 1024
def localCost (v x : Path) (prev : Option ℕ) (m : ℕ) : ℚ :=
 if (edge v m).1=(edge x m).1 then 1/2 else gapPrice (stage m) prev
end
end Short2755.Primary.Trio.Track
