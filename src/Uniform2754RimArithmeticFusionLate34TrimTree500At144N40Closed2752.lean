import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock500At144N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At150N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At156N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At162N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At168N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At174N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock500At180N4Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At144N40
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock500At144N6.support ++ TrimBlock500At150N6.support ++ TrimBlock500At156N6.support ++ TrimBlock500At162N6.support ++ TrimBlock500At168N6.support ++ TrimBlock500At174N6.support ++ TrimBlock500At180N4.support
def answer (c h : Nat) := TrimBlock500At144N6.answer c h + TrimBlock500At150N6.answer c h + TrimBlock500At156N6.answer c h + TrimBlock500At162N6.answer c h + TrimBlock500At168N6.answer c h + TrimBlock500At174N6.answer c h + TrimBlock500At180N4.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock500At144N6.certified) TrimBlock500At150N6.certified) TrimBlock500At156N6.certified) TrimBlock500At162N6.certified) TrimBlock500At168N6.certified) TrimBlock500At174N6.certified) TrimBlock500At180N4.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n)
    ((Adaptive.Support500.routes.drop 144).take 40) answer := by
  have e : (Adaptive.Support500.routes.drop 144).take 40 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At144N40
