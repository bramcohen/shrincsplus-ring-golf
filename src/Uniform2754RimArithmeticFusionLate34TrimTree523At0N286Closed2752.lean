import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree523PartBClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At0N286
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := Adaptive.Support523.routes
def answer (c h : Nat) := Direct.answerZip n w 56 Depot.table support TrimTree523PartB.shifts c h

private abbrev S (lo k : Nat)
    (h1 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop lo).take k) ((TrimTree523PartB.shifts.drop lo).take k) = true)
    (h2 : Direct.passZip n w 56 Depot.table (Adaptive.Support523.routes.drop (lo + k)) (TrimTree523PartB.shifts.drop (lo + k)) = true) :=
  Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts lo k h1 h2

private theorem passAll : Direct.passZip n w 56 Depot.table support TrimTree523PartB.shifts = true :=
  S 0 16 (by decide +kernel) (S 16 16 (by decide +kernel) (S 32 16 (by decide +kernel) (S 48 16 (by decide +kernel) (S 64 16 (by decide +kernel) (S 80 16 (by decide +kernel) (S 96 16 (by decide +kernel) (S 112 16 (by decide +kernel) TrimTree523PartB.passTail)))))))

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) support answer :=
  Direct.chainZip passAll

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (2,3) ≤ n) Adaptive.Support523.routes answer :=
  certified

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
