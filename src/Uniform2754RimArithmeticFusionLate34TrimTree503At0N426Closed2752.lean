import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At0N384Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree503At384N42Closed2752

/-! Shrink2752.md, complete direct support for route 503. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At0N426
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree503At0N384.support ++ TrimTree503At384N42.support
def answer (c h : Nat) := TrimTree503At0N384.answer c h + TrimTree503At384N42.answer c h

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.append (TrimTree503At0N384.certified) TrimTree503At384N42.certified

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) Adaptive.Support503.routes answer := by
  have e : Adaptive.Support503.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (0,3) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) Adaptive.Support503.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At0N426
