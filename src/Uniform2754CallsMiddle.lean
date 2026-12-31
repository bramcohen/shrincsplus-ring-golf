import Uniform2754CallsTree
import Uniform2754CallsGate
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
open scoped Classical
set_option maxHeartbeats 550000
set_option maxRecDepth 2300
namespace Wire
def clash {m : ℕ} (c : Column m 7) : Prop :=
 ∃ j : Fin 7, ¬ Function.Injective (merkleNodeOf ∘ c j.succ)
variable (w : Width) (p : Place) (x : Bases)
def sideBad (a : Side w) := (clash a.1.1 ∨ clash a.1.2) ∨ clash a.2
def bundleBad (a : Bundle w) := sideBad w a.1.1 ∨ sideBad w a.1.2
def intermediate (h : Draw) :=
 ∃ i : Fin w.owners, let o := i.castLE (width_le w)
   bundleBad w ((raw p w o (x o).1 (x o).2).get h)
end Wire
end
end Uniform2754.Calls
