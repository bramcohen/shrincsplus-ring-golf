import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At0N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At48N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At96N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At144N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At192N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At240N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At288N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree501At336N32Closed2752

/-! Shrink2752.md, complete direct support for route 501. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At0N368
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree501At0N48.support ++ TrimTree501At48N48.support ++ TrimTree501At96N48.support ++ TrimTree501At144N48.support ++ TrimTree501At192N48.support ++ TrimTree501At240N48.support ++ TrimTree501At288N48.support ++ TrimTree501At336N32.support
def answer (c h : Nat) := TrimTree501At0N48.answer c h + TrimTree501At48N48.answer c h + TrimTree501At96N48.answer c h + TrimTree501At144N48.answer c h + TrimTree501At192N48.answer c h + TrimTree501At240N48.answer c h + TrimTree501At288N48.answer c h + TrimTree501At336N32.answer c h

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimTree501At0N48.certified) TrimTree501At48N48.certified) TrimTree501At96N48.certified) TrimTree501At144N48.certified) TrimTree501At192N48.certified) TrimTree501At240N48.certified) TrimTree501At288N48.certified) TrimTree501At336N32.certified

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) Adaptive.Support501.routes answer := by
  have e : Adaptive.Support501.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (0,1) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) Adaptive.Support501.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At0N368
