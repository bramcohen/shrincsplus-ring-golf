import Uniform2754HeaderScale
import Uniform2754DrawPrice
import Alias29Moment
import Uniform2754DrawReplay
import Alias29HighReplay
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
def highReplay {c : Load.Charges} (a : Load.HighLaw c)
    (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (t : K → Carry)
    (μ : Law I) (y : Place → I → ℚ) := ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
    batch (Draw2754.conditionalDraw (m k) (t k)) (a.readAt m k j)
     (2^40+w.cap) (fun _ => 0) default
end
end Short2755.Primary.RootGame.Alias29.Draw2754
