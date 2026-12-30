import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticFusionLate34TrimBlock511At96N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At102N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At108N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At114N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At120N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At126N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At132N6Closed2752
import Uniform2754RimArithmeticFusionLate34TrimBlock511At138N6Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At96N48
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimBlock511At96N6.support ++ TrimBlock511At102N6.support ++ TrimBlock511At108N6.support ++ TrimBlock511At114N6.support ++ TrimBlock511At120N6.support ++ TrimBlock511At126N6.support ++ TrimBlock511At132N6.support ++ TrimBlock511At138N6.support
def answer (c h : Nat) := TrimBlock511At96N6.answer c h + TrimBlock511At102N6.answer c h + TrimBlock511At108N6.answer c h + TrimBlock511At114N6.answer c h + TrimBlock511At120N6.answer c h + TrimBlock511At126N6.answer c h + TrimBlock511At132N6.answer c h + TrimBlock511At138N6.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimBlock511At96N6.certified) TrimBlock511At102N6.certified) TrimBlock511At108N6.certified) TrimBlock511At114N6.certified) TrimBlock511At120N6.certified) TrimBlock511At126N6.certified) TrimBlock511At132N6.certified) TrimBlock511At138N6.certified
#print axioms certified

theorem segment : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n)
    ((Adaptive.Support511.routes.drop 96).take 48) answer := by
  have e : (Adaptive.Support511.routes.drop 96).take 48 = support := rfl
  rw [e]
  exact certified
#print axioms segment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At96N48
