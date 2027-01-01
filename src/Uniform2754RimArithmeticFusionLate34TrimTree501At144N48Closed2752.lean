import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock501At144N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At150N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At156N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At162N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At168N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At174N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At180N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock501At186N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At144N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock501At144N6.support ++ TrimBlock501At150N6.support ++ TrimBlock501At156N6.support ++ TrimBlock501At162N6.support ++ TrimBlock501At168N6.support ++ TrimBlock501At174N6.support ++ TrimBlock501At180N6.support ++ TrimBlock501At186N6.support
def answer (c h : Nat) := TrimBlock501At144N6.answer c h + TrimBlock501At150N6.answer c h + TrimBlock501At156N6.answer c h + TrimBlock501At162N6.answer c h + TrimBlock501At168N6.answer c h + TrimBlock501At174N6.answer c h + TrimBlock501At180N6.answer c h + TrimBlock501At186N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock501At144N6.certified) TrimBlock501At150N6.certified) TrimBlock501At156N6.certified) TrimBlock501At162N6.certified) TrimBlock501At168N6.certified) TrimBlock501At174N6.certified) TrimBlock501At180N6.certified) TrimBlock501At186N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,1) ≤ n)
    ((Adaptive.Support501.routes.drop 144).take 48) answer := by
  have e : (Adaptive.Support501.routes.drop 144).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree501At144N48
