import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock511At144N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At150N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At156N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At162N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At168N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At174N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At180N4Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At144N40
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock511At144N6.support ++ TrimBlock511At150N6.support ++ TrimBlock511At156N6.support ++ TrimBlock511At162N6.support ++ TrimBlock511At168N6.support ++ TrimBlock511At174N6.support ++ TrimBlock511At180N4.support
def answer (c h : Nat) := TrimBlock511At144N6.answer c h + TrimBlock511At150N6.answer c h + TrimBlock511At156N6.answer c h + TrimBlock511At162N6.answer c h + TrimBlock511At168N6.answer c h + TrimBlock511At174N6.answer c h + TrimBlock511At180N4.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock511At144N6.certified) TrimBlock511At150N6.certified) TrimBlock511At156N6.certified) TrimBlock511At162N6.certified) TrimBlock511At168N6.certified) TrimBlock511At174N6.certified) TrimBlock511At180N4.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n)
    ((Adaptive.Support511.routes.drop 144).take 40) answer := by
  have e : (Adaptive.Support511.routes.drop 144).take 40 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At144N40
