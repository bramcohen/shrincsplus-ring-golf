import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock502At48N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At54N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At60N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At66N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At72N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At78N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At84N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At90N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At48N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock502At48N6.support ++ TrimBlock502At54N6.support ++ TrimBlock502At60N6.support ++ TrimBlock502At66N6.support ++ TrimBlock502At72N6.support ++ TrimBlock502At78N6.support ++ TrimBlock502At84N6.support ++ TrimBlock502At90N6.support
def answer (c h : Nat) := TrimBlock502At48N6.answer c h + TrimBlock502At54N6.answer c h + TrimBlock502At60N6.answer c h + TrimBlock502At66N6.answer c h + TrimBlock502At72N6.answer c h + TrimBlock502At78N6.answer c h + TrimBlock502At84N6.answer c h + TrimBlock502At90N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock502At48N6.certified) TrimBlock502At54N6.certified) TrimBlock502At60N6.certified) TrimBlock502At66N6.certified) TrimBlock502At72N6.certified) TrimBlock502At78N6.certified) TrimBlock502At84N6.certified) TrimBlock502At90N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 48).take 48) answer := by
  have e : (Adaptive.Support502.routes.drop 48).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At48N48
