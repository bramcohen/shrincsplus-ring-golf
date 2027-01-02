import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At96N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At102N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At108N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At114N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At120N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At126N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At132N6Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimBlock900At138N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At96N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock900At96N6.support ++ TrimBlock900At102N6.support ++ TrimBlock900At108N6.support ++ TrimBlock900At114N6.support ++ TrimBlock900At120N6.support ++ TrimBlock900At126N6.support ++ TrimBlock900At132N6.support ++ TrimBlock900At138N6.support
def answer (c h : Nat) := TrimBlock900At96N6.answer c h + TrimBlock900At102N6.answer c h + TrimBlock900At108N6.answer c h + TrimBlock900At114N6.answer c h + TrimBlock900At120N6.answer c h + TrimBlock900At126N6.answer c h + TrimBlock900At132N6.answer c h + TrimBlock900At138N6.answer c h
theorem certified : Chain n w 179 Depot.table Depot.demand support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock900At96N6.certified) TrimBlock900At102N6.certified) TrimBlock900At108N6.certified) TrimBlock900At114N6.certified) TrimBlock900At120N6.certified) TrimBlock900At126N6.certified) TrimBlock900At132N6.certified) TrimBlock900At138N6.certified
#print axioms certified

theorem segment : Chain n w 179 Depot.table Depot.demand
    ((Adaptive.Support900.routes.drop 96).take 48) answer := by
  have e : (Adaptive.Support900.routes.drop 96).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At96N48
