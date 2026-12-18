import CanonicalRows
import PulseKernel
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 150000
set_option maxRecDepth 10000
variable (i : Fin 31)

def pulseRaw (seven : Bool) := Block.total (load i) seven (Block.pulseKernel (load i) seven) (curve i)

def pulse : ModelRow i :=
  assembled i (pulseRaw i) (seamCost i) (fun p h => by rw [seamCost,dif_pos h])
    (fun p h => ⟨Block.pulseKernel (load i) (aliasSide p),
      Block.pulseReady _ _ _ (targets p _ h (fun t => of_decide_eq_true t)),le_rfl⟩)

def pulseAmount := modelAmount i (pulse i)
theorem pulsePrices :
    ∀ j ∈ RootGame.AllRows.range13, ∃ r : ModelRow j, modelAmount j r ≤ pulseAmount j :=
  fun j _ => ⟨pulse j,le_rfl⟩
#print axioms pulsePrices
end
end Short2755.Primary.Trio.Track.Both
