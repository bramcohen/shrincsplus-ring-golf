import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock512At240N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At246N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At252N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At258N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At264N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At270N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At276N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At282N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At240N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock512At240N6.support ++ TrimBlock512At246N6.support ++ TrimBlock512At252N6.support ++ TrimBlock512At258N6.support ++ TrimBlock512At264N6.support ++ TrimBlock512At270N6.support ++ TrimBlock512At276N6.support ++ TrimBlock512At282N6.support
def answer (c h : Nat) := TrimBlock512At240N6.answer c h + TrimBlock512At246N6.answer c h + TrimBlock512At252N6.answer c h + TrimBlock512At258N6.answer c h + TrimBlock512At264N6.answer c h + TrimBlock512At270N6.answer c h + TrimBlock512At276N6.answer c h + TrimBlock512At282N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock512At240N6.certified) TrimBlock512At246N6.certified) TrimBlock512At252N6.certified) TrimBlock512At258N6.certified) TrimBlock512At264N6.certified) TrimBlock512At270N6.certified) TrimBlock512At276N6.certified) TrimBlock512At282N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n)
    ((Adaptive.Support512.routes.drop 240).take 48) answer := by
  have e : (Adaptive.Support512.routes.drop 240).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At240N48
