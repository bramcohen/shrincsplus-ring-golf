import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock523At240N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At246N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At252N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At258N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At264N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At270N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At276N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At282N4Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At240N46
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock523At240N6.support ++ TrimBlock523At246N6.support ++ TrimBlock523At252N6.support ++ TrimBlock523At258N6.support ++ TrimBlock523At264N6.support ++ TrimBlock523At270N6.support ++ TrimBlock523At276N6.support ++ TrimBlock523At282N4.support
def answer (c h : Nat) := TrimBlock523At240N6.answer c h + TrimBlock523At246N6.answer c h + TrimBlock523At252N6.answer c h + TrimBlock523At258N6.answer c h + TrimBlock523At264N6.answer c h + TrimBlock523At270N6.answer c h + TrimBlock523At276N6.answer c h + TrimBlock523At282N4.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock523At240N6.certified) TrimBlock523At246N6.certified) TrimBlock523At252N6.certified) TrimBlock523At258N6.certified) TrimBlock523At264N6.certified) TrimBlock523At270N6.certified) TrimBlock523At276N6.certified) TrimBlock523At282N4.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n)
    ((Adaptive.Support523.routes.drop 240).take 46) answer := by
  have e : (Adaptive.Support523.routes.drop 240).take 46 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At240N46
