import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock502At384N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At390N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At396N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At402N4Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At384N22
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock502At384N6.support ++ TrimBlock502At390N6.support ++ TrimBlock502At396N6.support ++ TrimBlock502At402N4.support
def answer (c h : Nat) := TrimBlock502At384N6.answer c h + TrimBlock502At390N6.answer c h + TrimBlock502At396N6.answer c h + TrimBlock502At402N4.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (TrimBlock502At384N6.certified) TrimBlock502At390N6.certified) TrimBlock502At396N6.certified) TrimBlock502At402N4.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 384).take 22) answer := by
  have e : (Adaptive.Support502.routes.drop 384).take 22 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At384N22
