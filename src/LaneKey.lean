import WordSeries
import WordCDF
import WordGate
import BlockFactor
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population
def cutScript (t : ℕ) (s : Script) : Script :=
 ⟨false,fun n => if stage n.val=t then s.word n else .none,
  if t=13 then s.endBit else none,if t=13 then s.projection else none⟩
variable (i : Fin 31) (x : Phys) (l : Lane)
def blockKey (t : ℕ) (a : Item i x) := fun j => cutScript t (script x (paths i x a j))
end
end Short2755.Primary.Trio.Track.Block
