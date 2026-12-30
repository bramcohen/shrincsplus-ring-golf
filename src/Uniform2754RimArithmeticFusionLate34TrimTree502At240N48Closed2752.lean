import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock502At240N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At246N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At252N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At258N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At264N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At270N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At276N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At282N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At240N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock502At240N6.support ++ TrimBlock502At246N6.support ++ TrimBlock502At252N6.support ++ TrimBlock502At258N6.support ++ TrimBlock502At264N6.support ++ TrimBlock502At270N6.support ++ TrimBlock502At276N6.support ++ TrimBlock502At282N6.support
def answer (c h : Nat) := TrimBlock502At240N6.answer c h + TrimBlock502At246N6.answer c h + TrimBlock502At252N6.answer c h + TrimBlock502At258N6.answer c h + TrimBlock502At264N6.answer c h + TrimBlock502At270N6.answer c h + TrimBlock502At276N6.answer c h + TrimBlock502At282N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock502At240N6.certified) TrimBlock502At246N6.certified) TrimBlock502At252N6.certified) TrimBlock502At258N6.certified) TrimBlock502At264N6.certified) TrimBlock502At270N6.certified) TrimBlock502At276N6.certified) TrimBlock502At282N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 240).take 48) answer := by
  have e : (Adaptive.Support502.routes.drop 240).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At240N48
