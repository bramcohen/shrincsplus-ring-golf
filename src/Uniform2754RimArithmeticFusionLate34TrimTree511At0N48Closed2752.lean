import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock511At0N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At6N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At12N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At18N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At24N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At30N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At36N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At42N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At0N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock511At0N6.support ++ TrimBlock511At6N6.support ++ TrimBlock511At12N6.support ++ TrimBlock511At18N6.support ++ TrimBlock511At24N6.support ++ TrimBlock511At30N6.support ++ TrimBlock511At36N6.support ++ TrimBlock511At42N6.support
def answer (c h : Nat) := TrimBlock511At0N6.answer c h + TrimBlock511At6N6.answer c h + TrimBlock511At12N6.answer c h + TrimBlock511At18N6.answer c h + TrimBlock511At24N6.answer c h + TrimBlock511At30N6.answer c h + TrimBlock511At36N6.answer c h + TrimBlock511At42N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock511At0N6.certified) TrimBlock511At6N6.certified) TrimBlock511At12N6.certified) TrimBlock511At18N6.certified) TrimBlock511At24N6.certified) TrimBlock511At30N6.certified) TrimBlock511At36N6.certified) TrimBlock511At42N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n)
    ((Adaptive.Support511.routes.drop 0).take 48) answer := by
  have e : (Adaptive.Support511.routes.drop 0).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At0N48
