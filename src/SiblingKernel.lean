import SiblingLetters
import SiblingStages
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo

variable (q : ℕ) (seven : Bool)
def rankAt (t : Fin 14) (k r n d : ℕ) (y : Input q) : ℚ :=
  if admissible q seven t k r y then
    rowMass t d n (finiteAlphabet y.1 seven t y.2.1 y.2.2) else 0

def finiteEdge (s k r n d : ℕ) : ℚ :=
  roof (rankAt q seven (stageAt s) k r n d)

def finiteKernel : Kernel where
  edge := finiteEdge q seven
  pos := fun s k r n d => roofZero (rankAt q seven (stageAt s) k r n d)

theorem finiteReady (x : Phys) (h : ordinaryTarget x seven) :
    realized x seven q (finiteKernel q seven) := by
  intro t I M disj early
  refine ⟨finiteAlphabet x seven t I M,physicalModel x seven t I M early,?_⟩
  intro n d
  change rowMass t d n (finiteAlphabet x seven t I M) ≤ finiteEdge q seven t I.card M.card n d
  rw [finiteEdge,atFin]
  refine le_trans ?_ (roofAt (rankAt q seven t I.card M.card n d) (x,I,M))
  rw [rankAt,if_pos (show admissible q seven t I.card M.card (x,I,M) from ⟨h,disj,early,rfl,rfl⟩)]


#print axioms finiteReady
end
end Short2755.Primary.Trio.Track.Sibling
