import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock501At336N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At342N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At348N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At354N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At360N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At366N2Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At336N32
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock501At336N6.support ++ TrimBlock501At342N6.support ++ TrimBlock501At348N6.support ++ TrimBlock501At354N6.support ++ TrimBlock501At360N6.support ++ TrimBlock501At366N2.support
def answer (c h : Nat) := TrimBlock501At336N6.answer c h + TrimBlock501At342N6.answer c h + TrimBlock501At348N6.answer c h + TrimBlock501At354N6.answer c h + TrimBlock501At360N6.answer c h + TrimBlock501At366N2.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock501At336N6.certified) TrimBlock501At342N6.certified) TrimBlock501At348N6.certified) TrimBlock501At354N6.certified) TrimBlock501At360N6.certified) TrimBlock501At366N2.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n)
    ((Adaptive.Support501.routes.drop 336).take 32) answer := by
  have e : (Adaptive.Support501.routes.drop 336).take 32 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At336N32
