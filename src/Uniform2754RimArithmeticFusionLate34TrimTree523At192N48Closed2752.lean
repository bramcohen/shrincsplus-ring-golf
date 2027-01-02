import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock523At192N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At198N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At204N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At210N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At216N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At222N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At228N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock523At234N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At192N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock523At192N6.support ++ TrimBlock523At198N6.support ++ TrimBlock523At204N6.support ++ TrimBlock523At210N6.support ++ TrimBlock523At216N6.support ++ TrimBlock523At222N6.support ++ TrimBlock523At228N6.support ++ TrimBlock523At234N6.support
def answer (c h : Nat) := TrimBlock523At192N6.answer c h + TrimBlock523At198N6.answer c h + TrimBlock523At204N6.answer c h + TrimBlock523At210N6.answer c h + TrimBlock523At216N6.answer c h + TrimBlock523At222N6.answer c h + TrimBlock523At228N6.answer c h + TrimBlock523At234N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock523At192N6.certified) TrimBlock523At198N6.certified) TrimBlock523At204N6.certified) TrimBlock523At210N6.certified) TrimBlock523At216N6.certified) TrimBlock523At222N6.certified) TrimBlock523At228N6.certified) TrimBlock523At234N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n)
    ((Adaptive.Support523.routes.drop 192).take 48) answer := by
  have e : (Adaptive.Support523.routes.drop 192).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At192N48
