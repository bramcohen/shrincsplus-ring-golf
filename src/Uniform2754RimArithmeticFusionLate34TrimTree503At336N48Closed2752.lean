import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock503At336N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At342N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At348N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At354N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At360N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At366N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At372N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At378N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At336N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock503At336N6.support ++ TrimBlock503At342N6.support ++ TrimBlock503At348N6.support ++ TrimBlock503At354N6.support ++ TrimBlock503At360N6.support ++ TrimBlock503At366N6.support ++ TrimBlock503At372N6.support ++ TrimBlock503At378N6.support
def answer (c h : Nat) := TrimBlock503At336N6.answer c h + TrimBlock503At342N6.answer c h + TrimBlock503At348N6.answer c h + TrimBlock503At354N6.answer c h + TrimBlock503At360N6.answer c h + TrimBlock503At366N6.answer c h + TrimBlock503At372N6.answer c h + TrimBlock503At378N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock503At336N6.certified) TrimBlock503At342N6.certified) TrimBlock503At348N6.certified) TrimBlock503At354N6.certified) TrimBlock503At360N6.certified) TrimBlock503At366N6.certified) TrimBlock503At372N6.certified) TrimBlock503At378N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n)
    ((Adaptive.Support503.routes.drop 336).take 48) answer := by
  have e : (Adaptive.Support503.routes.drop 336).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At336N48
