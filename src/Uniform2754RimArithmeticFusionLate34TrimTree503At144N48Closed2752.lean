import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock503At144N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At150N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At156N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At162N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At168N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At174N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At180N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock503At186N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At144N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock503At144N6.support ++ TrimBlock503At150N6.support ++ TrimBlock503At156N6.support ++ TrimBlock503At162N6.support ++ TrimBlock503At168N6.support ++ TrimBlock503At174N6.support ++ TrimBlock503At180N6.support ++ TrimBlock503At186N6.support
def answer (c h : Nat) := TrimBlock503At144N6.answer c h + TrimBlock503At150N6.answer c h + TrimBlock503At156N6.answer c h + TrimBlock503At162N6.answer c h + TrimBlock503At168N6.answer c h + TrimBlock503At174N6.answer c h + TrimBlock503At180N6.answer c h + TrimBlock503At186N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock503At144N6.certified) TrimBlock503At150N6.certified) TrimBlock503At156N6.certified) TrimBlock503At162N6.certified) TrimBlock503At168N6.certified) TrimBlock503At174N6.certified) TrimBlock503At180N6.certified) TrimBlock503At186N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n)
    ((Adaptive.Support503.routes.drop 144).take 48) answer := by
  have e : (Adaptive.Support503.routes.drop 144).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At144N48
