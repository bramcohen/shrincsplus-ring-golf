import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock502At144N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At150N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At156N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At162N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At168N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At174N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At180N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock502At186N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At144N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock502At144N6.support ++ TrimBlock502At150N6.support ++ TrimBlock502At156N6.support ++ TrimBlock502At162N6.support ++ TrimBlock502At168N6.support ++ TrimBlock502At174N6.support ++ TrimBlock502At180N6.support ++ TrimBlock502At186N6.support
def answer (c h : Nat) := TrimBlock502At144N6.answer c h + TrimBlock502At150N6.answer c h + TrimBlock502At156N6.answer c h + TrimBlock502At162N6.answer c h + TrimBlock502At168N6.answer c h + TrimBlock502At174N6.answer c h + TrimBlock502At180N6.answer c h + TrimBlock502At186N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock502At144N6.certified) TrimBlock502At150N6.certified) TrimBlock502At156N6.certified) TrimBlock502At162N6.certified) TrimBlock502At168N6.certified) TrimBlock502At174N6.certified) TrimBlock502At180N6.certified) TrimBlock502At186N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n)
    ((Adaptive.Support502.routes.drop 144).take 48) answer := by
  have e : (Adaptive.Support502.routes.drop 144).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At144N48
