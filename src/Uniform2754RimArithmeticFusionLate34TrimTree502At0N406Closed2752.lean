import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree502At0N384Closed2752
import Uniform2754RimArithmeticFusionLate34TrimTree502At384N22Closed2752

/-! Shrink2752.md, complete direct support for route 502. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At0N406
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree502At0N384.support ++ TrimTree502At384N22.support
def answer (c h : Nat) := TrimTree502At0N384.answer c h + TrimTree502At384N22.answer c h

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (TrimTree502At0N384.certified) TrimTree502At384N22.certified

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) Adaptive.Support502.routes answer := by
  have e : Adaptive.Support502.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (0,2) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) Adaptive.Support502.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree502At0N406
