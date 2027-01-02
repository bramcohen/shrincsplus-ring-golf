import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At144N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At150N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At156N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At162N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At168N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At174N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At180N4Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At144N40
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock900At144N6.support ++ TrimBlock900At150N6.support ++ TrimBlock900At156N6.support ++ TrimBlock900At162N6.support ++ TrimBlock900At168N6.support ++ TrimBlock900At174N6.support ++ TrimBlock900At180N4.support
def answer (c h : Nat) := TrimBlock900At144N6.answer c h + TrimBlock900At150N6.answer c h + TrimBlock900At156N6.answer c h + TrimBlock900At162N6.answer c h + TrimBlock900At168N6.answer c h + TrimBlock900At174N6.answer c h + TrimBlock900At180N4.answer c h
theorem certified : Chain n w 179 Depot.table Depot.demand support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock900At144N6.certified) TrimBlock900At150N6.certified) TrimBlock900At156N6.certified) TrimBlock900At162N6.certified) TrimBlock900At168N6.certified) TrimBlock900At174N6.certified) TrimBlock900At180N4.certified
#print axioms certified

theorem segment : Chain n w 179 Depot.table Depot.demand
    ((Adaptive.Support900.routes.drop 144).take 40) answer := by
  have e : (Adaptive.Support900.routes.drop 144).take 40 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At144N40
