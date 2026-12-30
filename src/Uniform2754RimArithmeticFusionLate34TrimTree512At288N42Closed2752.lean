import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock512At288N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At294N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At300N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At306N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At312N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At318N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At324N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At288N42
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock512At288N6.support ++ TrimBlock512At294N6.support ++ TrimBlock512At300N6.support ++ TrimBlock512At306N6.support ++ TrimBlock512At312N6.support ++ TrimBlock512At318N6.support ++ TrimBlock512At324N6.support
def answer (c h : Nat) := TrimBlock512At288N6.answer c h + TrimBlock512At294N6.answer c h + TrimBlock512At300N6.answer c h + TrimBlock512At306N6.answer c h + TrimBlock512At312N6.answer c h + TrimBlock512At318N6.answer c h + TrimBlock512At324N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock512At288N6.certified) TrimBlock512At294N6.certified) TrimBlock512At300N6.certified) TrimBlock512At306N6.certified) TrimBlock512At312N6.certified) TrimBlock512At318N6.certified) TrimBlock512At324N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n)
    ((Adaptive.Support512.routes.drop 288).take 42) answer := by
  have e : (Adaptive.Support512.routes.drop 288).take 42 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At288N42
