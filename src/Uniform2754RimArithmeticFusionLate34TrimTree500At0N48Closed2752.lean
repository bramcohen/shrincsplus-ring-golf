import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock500At0N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At6N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At12N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At18N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At24N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At30N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At36N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At42N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At0N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock500At0N6.support ++ TrimBlock500At6N6.support ++ TrimBlock500At12N6.support ++ TrimBlock500At18N6.support ++ TrimBlock500At24N6.support ++ TrimBlock500At30N6.support ++ TrimBlock500At36N6.support ++ TrimBlock500At42N6.support
def answer (c h : Nat) := TrimBlock500At0N6.answer c h + TrimBlock500At6N6.answer c h + TrimBlock500At12N6.answer c h + TrimBlock500At18N6.answer c h + TrimBlock500At24N6.answer c h + TrimBlock500At30N6.answer c h + TrimBlock500At36N6.answer c h + TrimBlock500At42N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock500At0N6.certified) TrimBlock500At6N6.certified) TrimBlock500At12N6.certified) TrimBlock500At18N6.certified) TrimBlock500At24N6.certified) TrimBlock500At30N6.certified) TrimBlock500At36N6.certified) TrimBlock500At42N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n)
    ((Adaptive.Support500.routes.drop 0).take 48) answer := by
  have e : (Adaptive.Support500.routes.drop 0).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At0N48
