import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At0N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At48N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At96N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At144N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At192N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At240N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At288N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree513At336N10Closed2752

/-! Shrink2752.md, complete direct support for route 513. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree513At0N346
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree513At0N48.support ++ TrimTree513At48N48.support ++ TrimTree513At96N48.support ++ TrimTree513At144N48.support ++ TrimTree513At192N48.support ++ TrimTree513At240N48.support ++ TrimTree513At288N48.support ++ TrimTree513At336N10.support
def answer (c h : Nat) := TrimTree513At0N48.answer c h + TrimTree513At48N48.answer c h + TrimTree513At96N48.answer c h + TrimTree513At144N48.answer c h + TrimTree513At192N48.answer c h + TrimTree513At240N48.answer c h + TrimTree513At288N48.answer c h + TrimTree513At336N10.answer c h

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimTree513At0N48.certified) TrimTree513At48N48.certified) TrimTree513At96N48.certified) TrimTree513At144N48.certified) TrimTree513At192N48.certified) TrimTree513At240N48.certified) TrimTree513At288N48.certified) TrimTree513At336N10.certified

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) Adaptive.Support513.routes answer := by
  have e : Adaptive.Support513.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (1,3) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) Adaptive.Support513.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree513At0N346
