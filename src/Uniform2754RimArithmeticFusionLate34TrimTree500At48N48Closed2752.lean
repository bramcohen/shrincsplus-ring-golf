import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock500At48N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At54N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At60N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At66N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At72N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At78N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At84N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At90N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At48N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock500At48N6.support ++ TrimBlock500At54N6.support ++ TrimBlock500At60N6.support ++ TrimBlock500At66N6.support ++ TrimBlock500At72N6.support ++ TrimBlock500At78N6.support ++ TrimBlock500At84N6.support ++ TrimBlock500At90N6.support
def answer (c h : Nat) := TrimBlock500At48N6.answer c h + TrimBlock500At54N6.answer c h + TrimBlock500At60N6.answer c h + TrimBlock500At66N6.answer c h + TrimBlock500At72N6.answer c h + TrimBlock500At78N6.answer c h + TrimBlock500At84N6.answer c h + TrimBlock500At90N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock500At48N6.certified) TrimBlock500At54N6.certified) TrimBlock500At60N6.certified) TrimBlock500At66N6.certified) TrimBlock500At72N6.certified) TrimBlock500At78N6.certified) TrimBlock500At84N6.certified) TrimBlock500At90N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n)
    ((Adaptive.Support500.routes.drop 48).take 48) answer := by
  have e : (Adaptive.Support500.routes.drop 48).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At48N48
