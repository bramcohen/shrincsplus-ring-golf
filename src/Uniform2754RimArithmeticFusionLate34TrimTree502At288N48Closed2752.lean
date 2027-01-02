import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock502At288N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At294N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At300N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At306N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At312N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At318N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At324N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At330N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At288N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock502At288N6.support ++ TrimBlock502At294N6.support ++ TrimBlock502At300N6.support ++ TrimBlock502At306N6.support ++ TrimBlock502At312N6.support ++ TrimBlock502At318N6.support ++ TrimBlock502At324N6.support ++ TrimBlock502At330N6.support
def answer (c h : Nat) := TrimBlock502At288N6.answer c h + TrimBlock502At294N6.answer c h + TrimBlock502At300N6.answer c h + TrimBlock502At306N6.answer c h + TrimBlock502At312N6.answer c h + TrimBlock502At318N6.answer c h + TrimBlock502At324N6.answer c h + TrimBlock502At330N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock502At288N6.certified) TrimBlock502At294N6.certified) TrimBlock502At300N6.certified) TrimBlock502At306N6.certified) TrimBlock502At312N6.certified) TrimBlock502At318N6.certified) TrimBlock502At324N6.certified) TrimBlock502At330N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 288).take 48) answer := by
  have e : (Adaptive.Support502.routes.drop 288).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At288N48
