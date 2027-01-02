import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimTree503At0N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At48N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At96N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At144N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At192N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At240N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At288N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At336N48Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At0N384
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree503At0N48.support ++ TrimTree503At48N48.support ++ TrimTree503At96N48.support ++ TrimTree503At144N48.support ++ TrimTree503At192N48.support ++ TrimTree503At240N48.support ++ TrimTree503At288N48.support ++ TrimTree503At336N48.support
def answer (c h : Nat) := TrimTree503At0N48.answer c h + TrimTree503At48N48.answer c h + TrimTree503At96N48.answer c h + TrimTree503At144N48.answer c h + TrimTree503At192N48.answer c h + TrimTree503At240N48.answer c h + TrimTree503At288N48.answer c h + TrimTree503At336N48.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimTree503At0N48.certified) TrimTree503At48N48.certified) TrimTree503At96N48.certified) TrimTree503At144N48.certified) TrimTree503At192N48.certified) TrimTree503At240N48.certified) TrimTree503At288N48.certified) TrimTree503At336N48.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n)
    ((Adaptive.Support503.routes.drop 0).take 384) answer := by
  have e : (Adaptive.Support503.routes.drop 0).take 384 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At0N384
