import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At0N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At6N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At12N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At18N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At24N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At30N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At36N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At42N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At0N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock900At0N6.support ++ TrimBlock900At6N6.support ++ TrimBlock900At12N6.support ++ TrimBlock900At18N6.support ++ TrimBlock900At24N6.support ++ TrimBlock900At30N6.support ++ TrimBlock900At36N6.support ++ TrimBlock900At42N6.support
def answer (c h : Nat) := TrimBlock900At0N6.answer c h + TrimBlock900At6N6.answer c h + TrimBlock900At12N6.answer c h + TrimBlock900At18N6.answer c h + TrimBlock900At24N6.answer c h + TrimBlock900At30N6.answer c h + TrimBlock900At36N6.answer c h + TrimBlock900At42N6.answer c h
theorem certified : Chain n w 179 Depot.table Depot.demand support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock900At0N6.certified) TrimBlock900At6N6.certified) TrimBlock900At12N6.certified) TrimBlock900At18N6.certified) TrimBlock900At24N6.certified) TrimBlock900At30N6.certified) TrimBlock900At36N6.certified) TrimBlock900At42N6.certified
#print axioms certified

theorem segment : Chain n w 179 Depot.table Depot.demand
    ((Adaptive.Support900.routes.drop 0).take 48) answer := by
  have e : (Adaptive.Support900.routes.drop 0).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At0N48
