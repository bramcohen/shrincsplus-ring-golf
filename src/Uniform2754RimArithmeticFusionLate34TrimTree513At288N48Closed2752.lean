import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock513At288N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At294N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At300N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At306N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At312N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At318N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At324N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At330N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree513At288N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock513At288N6.support ++ TrimBlock513At294N6.support ++ TrimBlock513At300N6.support ++ TrimBlock513At306N6.support ++ TrimBlock513At312N6.support ++ TrimBlock513At318N6.support ++ TrimBlock513At324N6.support ++ TrimBlock513At330N6.support
def answer (c h : Nat) := TrimBlock513At288N6.answer c h + TrimBlock513At294N6.answer c h + TrimBlock513At300N6.answer c h + TrimBlock513At306N6.answer c h + TrimBlock513At312N6.answer c h + TrimBlock513At318N6.answer c h + TrimBlock513At324N6.answer c h + TrimBlock513At330N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock513At288N6.certified) TrimBlock513At294N6.certified) TrimBlock513At300N6.certified) TrimBlock513At306N6.certified) TrimBlock513At312N6.certified) TrimBlock513At318N6.certified) TrimBlock513At324N6.certified) TrimBlock513At330N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n)
    ((Adaptive.Support513.routes.drop 288).take 48) answer := by
  have e : (Adaptive.Support513.routes.drop 288).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree513At288N48
