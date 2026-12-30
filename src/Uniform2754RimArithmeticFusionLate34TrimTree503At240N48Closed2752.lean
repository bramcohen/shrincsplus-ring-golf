import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock503At240N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At246N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At252N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At258N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At264N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At270N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At276N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At282N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At240N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock503At240N6.support ++ TrimBlock503At246N6.support ++ TrimBlock503At252N6.support ++ TrimBlock503At258N6.support ++ TrimBlock503At264N6.support ++ TrimBlock503At270N6.support ++ TrimBlock503At276N6.support ++ TrimBlock503At282N6.support
def answer (c h : Nat) := TrimBlock503At240N6.answer c h + TrimBlock503At246N6.answer c h + TrimBlock503At252N6.answer c h + TrimBlock503At258N6.answer c h + TrimBlock503At264N6.answer c h + TrimBlock503At270N6.answer c h + TrimBlock503At276N6.answer c h + TrimBlock503At282N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock503At240N6.certified) TrimBlock503At246N6.certified) TrimBlock503At252N6.certified) TrimBlock503At258N6.certified) TrimBlock503At264N6.certified) TrimBlock503At270N6.certified) TrimBlock503At276N6.certified) TrimBlock503At282N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n)
    ((Adaptive.Support503.routes.drop 240).take 48) answer := by
  have e : (Adaptive.Support503.routes.drop 240).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At240N48
