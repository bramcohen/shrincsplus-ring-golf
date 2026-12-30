import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock512At0N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At6N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At12N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At18N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At24N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At30N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At36N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock512At42N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At0N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock512At0N6.support ++ TrimBlock512At6N6.support ++ TrimBlock512At12N6.support ++ TrimBlock512At18N6.support ++ TrimBlock512At24N6.support ++ TrimBlock512At30N6.support ++ TrimBlock512At36N6.support ++ TrimBlock512At42N6.support
def answer (c h : Nat) := TrimBlock512At0N6.answer c h + TrimBlock512At6N6.answer c h + TrimBlock512At12N6.answer c h + TrimBlock512At18N6.answer c h + TrimBlock512At24N6.answer c h + TrimBlock512At30N6.answer c h + TrimBlock512At36N6.answer c h + TrimBlock512At42N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock512At0N6.certified) TrimBlock512At6N6.certified) TrimBlock512At12N6.certified) TrimBlock512At18N6.certified) TrimBlock512At24N6.certified) TrimBlock512At30N6.certified) TrimBlock512At36N6.certified) TrimBlock512At42N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n)
    ((Adaptive.Support512.routes.drop 0).take 48) answer := by
  have e : (Adaptive.Support512.routes.drop 0).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At0N48
