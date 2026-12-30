import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree511At0N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree511At48N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree511At96N48Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree511At144N40Closed2752

/-! Shrink2752.md, complete direct support for route 511. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At0N184
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree511At0N48.support ++ TrimTree511At48N48.support ++ TrimTree511At96N48.support ++ TrimTree511At144N40.support
def answer (c h : Nat) := TrimTree511At0N48.answer c h + TrimTree511At48N48.answer c h + TrimTree511At96N48.answer c h + TrimTree511At144N40.answer c h

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) support answer :=
  Direct.append (Direct.append (Direct.append (TrimTree511At0N48.certified) TrimTree511At48N48.certified) TrimTree511At96N48.certified) TrimTree511At144N40.certified

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) Adaptive.Support511.routes answer := by
  have e : Adaptive.Support511.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (1,1) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) Adaptive.Support511.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At0N184
