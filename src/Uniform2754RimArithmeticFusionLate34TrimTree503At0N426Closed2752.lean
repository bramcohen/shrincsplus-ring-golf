import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree503PartBClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree503At0N426
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := Adaptive.Support503.routes
def answer (c h : Nat) := Direct.answerZip n w 56 Depot.table support TrimTree503PartB.shifts c h

private abbrev S (lo k : Nat)
    (h1 : Direct.passZip n w 56 Depot.table ((Adaptive.Support503.routes.drop lo).take k) ((TrimTree503PartB.shifts.drop lo).take k) = true)
    (h2 : Direct.passZip n w 56 Depot.table (Adaptive.Support503.routes.drop (lo + k)) (TrimTree503PartB.shifts.drop (lo + k)) = true) :=
  Direct.passZip_drop_split Adaptive.Support503.routes TrimTree503PartB.shifts lo k h1 h2

private theorem passAll : Direct.passZip n w 56 Depot.table support TrimTree503PartB.shifts = true :=
  S 0 16 (by decide +kernel) (S 16 16 (by decide +kernel) (S 32 16 (by decide +kernel) (S 48 16 (by decide +kernel) (S 64 16 (by decide +kernel) (S 80 16 (by decide +kernel) (S 96 16 (by decide +kernel) (S 112 16 (by decide +kernel) (S 128 16 (by decide +kernel) (S 144 16 (by decide +kernel) (S 160 16 (by decide +kernel) (S 176 16 (by decide +kernel) (S 192 16 (by decide +kernel) TrimTree503PartB.passTail))))))))))))

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) support answer :=
  Direct.chainZip passAll

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,3) ≤ n) Adaptive.Support503.routes answer :=
  certified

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
