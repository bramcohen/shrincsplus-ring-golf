import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock503At48N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At54N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At60N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At66N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At72N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At78N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At84N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At90N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At48N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock503At48N6.support ++ TrimBlock503At54N6.support ++ TrimBlock503At60N6.support ++ TrimBlock503At66N6.support ++ TrimBlock503At72N6.support ++ TrimBlock503At78N6.support ++ TrimBlock503At84N6.support ++ TrimBlock503At90N6.support
def answer (c h : Nat) := TrimBlock503At48N6.answer c h + TrimBlock503At54N6.answer c h + TrimBlock503At60N6.answer c h + TrimBlock503At66N6.answer c h + TrimBlock503At72N6.answer c h + TrimBlock503At78N6.answer c h + TrimBlock503At84N6.answer c h + TrimBlock503At90N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock503At48N6.certified) TrimBlock503At54N6.certified) TrimBlock503At60N6.certified) TrimBlock503At66N6.certified) TrimBlock503At72N6.certified) TrimBlock503At78N6.certified) TrimBlock503At84N6.certified) TrimBlock503At90N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n)
    ((Adaptive.Support503.routes.drop 48).take 48) answer := by
  have e : (Adaptive.Support503.routes.drop 48).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At48N48
