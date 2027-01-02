import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock501At240N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At246N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At252N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At258N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At264N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At270N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At276N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At282N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At240N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock501At240N6.support ++ TrimBlock501At246N6.support ++ TrimBlock501At252N6.support ++ TrimBlock501At258N6.support ++ TrimBlock501At264N6.support ++ TrimBlock501At270N6.support ++ TrimBlock501At276N6.support ++ TrimBlock501At282N6.support
def answer (c h : Nat) := TrimBlock501At240N6.answer c h + TrimBlock501At246N6.answer c h + TrimBlock501At252N6.answer c h + TrimBlock501At258N6.answer c h + TrimBlock501At264N6.answer c h + TrimBlock501At270N6.answer c h + TrimBlock501At276N6.answer c h + TrimBlock501At282N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock501At240N6.certified) TrimBlock501At246N6.certified) TrimBlock501At252N6.certified) TrimBlock501At258N6.certified) TrimBlock501At264N6.certified) TrimBlock501At270N6.certified) TrimBlock501At276N6.certified) TrimBlock501At282N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n)
    ((Adaptive.Support501.routes.drop 240).take 48) answer := by
  have e : (Adaptive.Support501.routes.drop 240).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At240N48
