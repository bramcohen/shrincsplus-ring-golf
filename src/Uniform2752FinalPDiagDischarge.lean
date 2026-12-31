import Uniform2754HeaderPWindows
import Uniform2754DrawPrice
import Alias29Moment
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29HighReplay
import Alias29ExternalFees
import MomentMean
import Alias29Conditional
import Alias29Totals
import Alias29ContactsBill
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000
def diagAt (b v : ℚ) : ℚ := (cut b v)^2/(4*b)
def ordDiag (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ :=
 p.μ.ev (fun i => diagAt width (p.pre.amount (fun _ => 0) i))
theorem diagAt_nonneg {b : ℚ} (hb : 0 < b) (v : ℚ) : 0 ≤ diagAt b v :=
 div_nonneg (sq_nonneg _) (by linarith)
theorem sumFee_split {B : Type} [Fintype B] (g : Load.Grid B)
  (φ : _root_.Short2755.Primary.RootGame.Alias29.Block → ℚ) :
  g.sumFee φ = Reentry.tableCost (fun k i => (g.dist k i).ev fun b => φ (g.cell k i b)) := by
 unfold Load.Grid.sumFee Reentry.tableCost
 rw [Fintype.sum_prod_type]
 apply sum_congr rfl
 intro k _
 rw [Fintype.sum_prod_type]
 apply sum_congr rfl
 intro i _
 simp only [Law.ev, mul_sum]
 try (apply sum_congr rfl; intro b _; exact mul_assoc _ _ _)
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
#print axioms sumFee_split
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
