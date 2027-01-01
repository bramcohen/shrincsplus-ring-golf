import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock523At144N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At150N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At156N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At162N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At168N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At174N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At180N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At186N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At144N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock523At144N6.support ++ TrimBlock523At150N6.support ++ TrimBlock523At156N6.support ++ TrimBlock523At162N6.support ++ TrimBlock523At168N6.support ++ TrimBlock523At174N6.support ++ TrimBlock523At180N6.support ++ TrimBlock523At186N6.support
def answer (c h : Nat) := TrimBlock523At144N6.answer c h + TrimBlock523At150N6.answer c h + TrimBlock523At156N6.answer c h + TrimBlock523At162N6.answer c h + TrimBlock523At168N6.answer c h + TrimBlock523At174N6.answer c h + TrimBlock523At180N6.answer c h + TrimBlock523At186N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock523At144N6.certified) TrimBlock523At150N6.certified) TrimBlock523At156N6.certified) TrimBlock523At162N6.certified) TrimBlock523At168N6.certified) TrimBlock523At174N6.certified) TrimBlock523At180N6.certified) TrimBlock523At186N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n)
    ((Adaptive.Support523.routes.drop 144).take 48) answer := by
  have e : (Adaptive.Support523.routes.drop 144).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At144N48
