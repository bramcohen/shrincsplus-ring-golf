import ShrinkTrim2752
import Uniform2754RimArithmeticFusionEarly34TrimTree900At0N48Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimTree900At48N48Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimTree900At96N48Closed2752
import Uniform2754RimArithmeticFusionEarly34TrimTree900At144N40Closed2752

/-! Shrink2752.md, complete direct support for route 900. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At0N184
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := TrimTree900At0N48.support ++ TrimTree900At48N48.support ++ TrimTree900At96N48.support ++ TrimTree900At144N40.support
def answer (c h : Nat) := TrimTree900At0N48.answer c h + TrimTree900At48N48.answer c h + TrimTree900At96N48.answer c h + TrimTree900At144N40.answer c h

theorem certified : Chain n w 179 Depot.table Depot.demand support answer :=
  Direct.append (Direct.append (Direct.append (TrimTree900At0N48.certified) TrimTree900At48N48.certified) TrimTree900At96N48.certified) TrimTree900At144N40.certified

theorem ready : Chain n w 179 Depot.table Depot.demand Adaptive.Support900.routes answer := by
  have e : Adaptive.Support900.routes = support := rfl
  rw [e]
  exact certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c < 6 → answer c h = target c h) :
    Chain n w 179 Depot.table Depot.demand Adaptive.Support900.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedEarly34.TrimTree900At0N184
