import BlockState
import Origins
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population
structure Step where
 input : State
 triggers : ℕ
 output : ℕ
 deriving DecidableEq
abbrev Lane := Fin 14 → Step
variable {q : ℕ} (x : Phys) (v : Fin q → Path)
variable (i : Fin 31) (x : Phys) (last : ℕ → Curve) (seven : Bool)
abbrev Item := attainable i x
def paths (a : Item i x) : Fin (load i) → Path := replay i x ((labels i x).symm a)
end
end Short2755.Primary.Trio.Track.Block
