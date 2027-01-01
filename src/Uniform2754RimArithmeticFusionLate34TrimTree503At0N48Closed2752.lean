import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock503At0N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At6N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At12N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At18N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At24N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At30N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At36N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At42N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At0N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock503At0N6.support ++ TrimBlock503At6N6.support ++ TrimBlock503At12N6.support ++ TrimBlock503At18N6.support ++ TrimBlock503At24N6.support ++ TrimBlock503At30N6.support ++ TrimBlock503At36N6.support ++ TrimBlock503At42N6.support
def answer (c h : Nat) := TrimBlock503At0N6.answer c h + TrimBlock503At6N6.answer c h + TrimBlock503At12N6.answer c h + TrimBlock503At18N6.answer c h + TrimBlock503At24N6.answer c h + TrimBlock503At30N6.answer c h + TrimBlock503At36N6.answer c h + TrimBlock503At42N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock503At0N6.certified) TrimBlock503At6N6.certified) TrimBlock503At12N6.certified) TrimBlock503At18N6.certified) TrimBlock503At24N6.certified) TrimBlock503At30N6.certified) TrimBlock503At36N6.certified) TrimBlock503At42N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n)
    ((Adaptive.Support503.routes.drop 0).take 48) answer := by
  have e : (Adaptive.Support503.routes.drop 0).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At0N48
