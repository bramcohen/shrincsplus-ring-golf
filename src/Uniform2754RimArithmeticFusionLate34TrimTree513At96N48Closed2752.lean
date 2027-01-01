import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock513At96N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At102N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At108N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At114N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At120N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At126N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At132N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock513At138N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree513At96N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock513At96N6.support ++ TrimBlock513At102N6.support ++ TrimBlock513At108N6.support ++ TrimBlock513At114N6.support ++ TrimBlock513At120N6.support ++ TrimBlock513At126N6.support ++ TrimBlock513At132N6.support ++ TrimBlock513At138N6.support
def answer (c h : Nat) := TrimBlock513At96N6.answer c h + TrimBlock513At102N6.answer c h + TrimBlock513At108N6.answer c h + TrimBlock513At114N6.answer c h + TrimBlock513At120N6.answer c h + TrimBlock513At126N6.answer c h + TrimBlock513At132N6.answer c h + TrimBlock513At138N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock513At96N6.certified) TrimBlock513At102N6.certified) TrimBlock513At108N6.certified) TrimBlock513At114N6.certified) TrimBlock513At120N6.certified) TrimBlock513At126N6.certified) TrimBlock513At132N6.certified) TrimBlock513At138N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n)
    ((Adaptive.Support513.routes.drop 96).take 48) answer := by
  have e : (Adaptive.Support513.routes.drop 96).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree513At96N48
