import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At0N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At48N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At96N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At144N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At192N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At240N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree512At288N42Closed2752

/-! Shrink2752.md, complete direct support for route 512. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At0N330
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree512At0N48.support ++ TrimTree512At48N48.support ++ TrimTree512At96N48.support ++ TrimTree512At144N48.support ++ TrimTree512At192N48.support ++ TrimTree512At240N48.support ++ TrimTree512At288N42.support
def answer (c h : Nat) := TrimTree512At0N48.answer c h + TrimTree512At48N48.answer c h + TrimTree512At96N48.answer c h + TrimTree512At144N48.answer c h + TrimTree512At192N48.answer c h + TrimTree512At240N48.answer c h + TrimTree512At288N42.answer c h

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimTree512At0N48.certified) TrimTree512At48N48.certified) TrimTree512At96N48.certified) TrimTree512At144N48.certified) TrimTree512At192N48.certified) TrimTree512At240N48.certified) TrimTree512At288N42.certified

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n) Adaptive.Support512.routes answer := by
  have e : Adaptive.Support512.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (1,2) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,2) ≤ n) Adaptive.Support512.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree512At0N330
