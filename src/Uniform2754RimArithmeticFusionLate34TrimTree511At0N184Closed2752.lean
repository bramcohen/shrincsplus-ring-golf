import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticScaleAdaptiveCompact511
import Uniform2754RimArithmeticFusionDepotLate34Closed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree511At0N184
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := Adaptive.Support511.routes
private def shifts : List Nat := [0,0,1,1,0,1,1,0,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,1,1,2,2,1,2,2,1,2,2,2,2,2,2,1,1,4,4,2,4,4,2,3,2,2,3,2,2,2,2,1,2,2,1,0,0,1,1,0,1,1,0,2,2,3,3,2,3,3,2,1,1,3,3,2,3,3,2,4,3,3,2,4,3,3,2,2,2,1,2,2,1,3,3,3,3,3,3,2,2,2,2,2,2,2,2,1,1,4,3,3,3,4,3,3,3,3,3,2,3,3,2,3,2,2,2,3,2,2,2,2,2,1,2,2,1,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0]
def answer (c h : Nat) := Direct.answerZip n w 56 Depot.table support shifts c h

private abbrev S (lo k : Nat)
    (h1 : Direct.passZip n w 56 Depot.table ((Adaptive.Support511.routes.drop lo).take k) ((shifts.drop lo).take k) = true)
    (h2 : Direct.passZip n w 56 Depot.table (Adaptive.Support511.routes.drop (lo + k)) (shifts.drop (lo + k)) = true) :=
  Direct.passZip_drop_split Adaptive.Support511.routes shifts lo k h1 h2

private theorem passAll : Direct.passZip n w 56 Depot.table support shifts = true :=
  S 0 16 (by decide +kernel) (S 16 16 (by decide +kernel) (S 32 16 (by decide +kernel) (S 48 16 (by decide +kernel) (S 64 16 (by decide +kernel) (S 80 16 (by decide +kernel) (S 96 16 (by decide +kernel) (S 112 16 (by decide +kernel) (S 128 16 (by decide +kernel) (S 144 16 (by decide +kernel) (S 160 16 (by decide +kernel) (by decide +kernel)))))))))))

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) support answer :=
  Direct.chainZip passAll

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (1,1) ≤ n) Adaptive.Support511.routes answer :=
  certified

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
