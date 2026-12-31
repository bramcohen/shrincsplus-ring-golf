import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At48N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At54N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At60N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At66N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At72N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At78N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At84N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At90N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At48N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock900At48N6.support ++ TrimBlock900At54N6.support ++ TrimBlock900At60N6.support ++ TrimBlock900At66N6.support ++ TrimBlock900At72N6.support ++ TrimBlock900At78N6.support ++ TrimBlock900At84N6.support ++ TrimBlock900At90N6.support
def answer (c h : Nat) := TrimBlock900At48N6.answer c h + TrimBlock900At54N6.answer c h + TrimBlock900At60N6.answer c h + TrimBlock900At66N6.answer c h + TrimBlock900At72N6.answer c h + TrimBlock900At78N6.answer c h + TrimBlock900At84N6.answer c h + TrimBlock900At90N6.answer c h
theorem certified : Chain n w 179 Depot.table Depot.demand support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock900At48N6.certified) TrimBlock900At54N6.certified) TrimBlock900At60N6.certified) TrimBlock900At66N6.certified) TrimBlock900At72N6.certified) TrimBlock900At78N6.certified) TrimBlock900At84N6.certified) TrimBlock900At90N6.certified
#print axioms certified

theorem segment : Chain n w 179 Depot.table Depot.demand
    ((Adaptive.Support900.routes.drop 48).take 48) answer := by
  have e : (Adaptive.Support900.routes.drop 48).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At48N48
