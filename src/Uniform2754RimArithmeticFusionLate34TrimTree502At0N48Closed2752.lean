import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock502At0N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At6N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At12N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At18N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At24N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At30N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At36N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At42N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At0N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock502At0N6.support ++ TrimBlock502At6N6.support ++ TrimBlock502At12N6.support ++ TrimBlock502At18N6.support ++ TrimBlock502At24N6.support ++ TrimBlock502At30N6.support ++ TrimBlock502At36N6.support ++ TrimBlock502At42N6.support
def answer (c h : Nat) := TrimBlock502At0N6.answer c h + TrimBlock502At6N6.answer c h + TrimBlock502At12N6.answer c h + TrimBlock502At18N6.answer c h + TrimBlock502At24N6.answer c h + TrimBlock502At30N6.answer c h + TrimBlock502At36N6.answer c h + TrimBlock502At42N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock502At0N6.certified) TrimBlock502At6N6.certified) TrimBlock502At12N6.certified) TrimBlock502At18N6.certified) TrimBlock502At24N6.certified) TrimBlock502At30N6.certified) TrimBlock502At36N6.certified) TrimBlock502At42N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 0).take 48) answer := by
  have e : (Adaptive.Support502.routes.drop 0).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At0N48
