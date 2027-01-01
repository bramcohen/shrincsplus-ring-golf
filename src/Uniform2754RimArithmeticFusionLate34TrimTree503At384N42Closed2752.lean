import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock503At384N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At390N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At396N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At402N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At408N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At414N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At420N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At384N42
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock503At384N6.support ++ TrimBlock503At390N6.support ++ TrimBlock503At396N6.support ++ TrimBlock503At402N6.support ++ TrimBlock503At408N6.support ++ TrimBlock503At414N6.support ++ TrimBlock503At420N6.support
def answer (c h : Nat) := TrimBlock503At384N6.answer c h + TrimBlock503At390N6.answer c h + TrimBlock503At396N6.answer c h + TrimBlock503At402N6.answer c h + TrimBlock503At408N6.answer c h + TrimBlock503At414N6.answer c h + TrimBlock503At420N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock503At384N6.certified) TrimBlock503At390N6.certified) TrimBlock503At396N6.certified) TrimBlock503At402N6.certified) TrimBlock503At408N6.certified) TrimBlock503At414N6.certified) TrimBlock503At420N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n)
    ((Adaptive.Support503.routes.drop 384).take 42) answer := by
  have e : (Adaptive.Support503.routes.drop 384).take 42 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At384N42
