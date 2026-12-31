import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock502At336N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At342N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At348N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At354N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At360N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At366N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At372N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At378N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At336N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock502At336N6.support ++ TrimBlock502At342N6.support ++ TrimBlock502At348N6.support ++ TrimBlock502At354N6.support ++ TrimBlock502At360N6.support ++ TrimBlock502At366N6.support ++ TrimBlock502At372N6.support ++ TrimBlock502At378N6.support
def answer (c h : Nat) := TrimBlock502At336N6.answer c h + TrimBlock502At342N6.answer c h + TrimBlock502At348N6.answer c h + TrimBlock502At354N6.answer c h + TrimBlock502At360N6.answer c h + TrimBlock502At366N6.answer c h + TrimBlock502At372N6.answer c h + TrimBlock502At378N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock502At336N6.certified) TrimBlock502At342N6.certified) TrimBlock502At348N6.certified) TrimBlock502At354N6.certified) TrimBlock502At360N6.certified) TrimBlock502At366N6.certified) TrimBlock502At372N6.certified) TrimBlock502At378N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 336).take 48) answer := by
  have e : (Adaptive.Support502.routes.drop 336).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At336N48
