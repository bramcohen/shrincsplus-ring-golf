import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree523At0N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree523At48N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree523At96N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree523At144N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree523At192N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree523At240N46Closed2752

/-! Shrink2752.md, complete direct support for route 523. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At0N286
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree523At0N48.support ++ TrimTree523At48N48.support ++ TrimTree523At96N48.support ++ TrimTree523At144N48.support ++ TrimTree523At192N48.support ++ TrimTree523At240N46.support
def answer (c h : Nat) := TrimTree523At0N48.answer c h + TrimTree523At48N48.answer c h + TrimTree523At96N48.answer c h + TrimTree523At144N48.answer c h + TrimTree523At192N48.answer c h + TrimTree523At240N46.answer c h

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (Direct.append (Direct.append (TrimTree523At0N48.certified) TrimTree523At48N48.certified) TrimTree523At96N48.certified) TrimTree523At144N48.certified) TrimTree523At192N48.certified) TrimTree523At240N46.certified

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) Adaptive.Support523.routes answer := by
  have e : Adaptive.Support523.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (2,3) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) Adaptive.Support523.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At0N286
