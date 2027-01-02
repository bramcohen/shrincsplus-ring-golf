import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree513PartBClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree513At0N346
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := Adaptive.Support513.routes
def answer (c h : Nat) := Direct.answerZip n w 56 Depot.table support TrimTree513PartB.shifts c h

private abbrev S (lo k : Nat)
    (h1 : Direct.passZip n w 56 Depot.table ((Adaptive.Support513.routes.drop lo).take k) ((TrimTree513PartB.shifts.drop lo).take k) = true)
    (h2 : Direct.passZip n w 56 Depot.table (Adaptive.Support513.routes.drop (lo + k)) (TrimTree513PartB.shifts.drop (lo + k)) = true) :=
  Direct.passZip_drop_split Adaptive.Support513.routes TrimTree513PartB.shifts lo k h1 h2

private theorem passAll : Direct.passZip n w 56 Depot.table support TrimTree513PartB.shifts = true :=
  S 0 16 (by decide +kernel) (S 16 16 (by decide +kernel) (S 32 16 (by decide +kernel) (S 48 16 (by decide +kernel) (S 64 16 (by decide +kernel) (S 80 16 (by decide +kernel) (S 96 16 (by decide +kernel) (S 112 16 (by decide +kernel) (S 128 16 (by decide +kernel) (S 144 16 (by decide +kernel) TrimTree513PartB.passTail)))))))))

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) support answer :=
  Direct.chainZip passAll

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,3) ≤ n) Adaptive.Support513.routes answer :=
  certified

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
