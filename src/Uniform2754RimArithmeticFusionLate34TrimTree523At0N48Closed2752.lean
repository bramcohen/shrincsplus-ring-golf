import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock523At0N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At6N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At12N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At18N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At24N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At30N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At36N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At42N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At0N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock523At0N6.support ++ TrimBlock523At6N6.support ++ TrimBlock523At12N6.support ++ TrimBlock523At18N6.support ++ TrimBlock523At24N6.support ++ TrimBlock523At30N6.support ++ TrimBlock523At36N6.support ++ TrimBlock523At42N6.support
def answer (c h : Nat) := TrimBlock523At0N6.answer c h + TrimBlock523At6N6.answer c h + TrimBlock523At12N6.answer c h + TrimBlock523At18N6.answer c h + TrimBlock523At24N6.answer c h + TrimBlock523At30N6.answer c h + TrimBlock523At36N6.answer c h + TrimBlock523At42N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock523At0N6.certified) TrimBlock523At6N6.certified) TrimBlock523At12N6.certified) TrimBlock523At18N6.certified) TrimBlock523At24N6.certified) TrimBlock523At30N6.certified) TrimBlock523At36N6.certified) TrimBlock523At42N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n)
    ((Adaptive.Support523.routes.drop 0).take 48) answer := by
  have e : (Adaptive.Support523.routes.drop 0).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At0N48
