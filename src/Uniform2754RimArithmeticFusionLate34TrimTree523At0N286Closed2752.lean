import ShrinkTrim2752
import Uniform2754RimArithmeticFusionLate34TrimTree523PartBClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree523At0N286
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := Adaptive.Support523.routes
def answer (c h : Nat) := Direct.answerZip n w 56 Depot.table support TrimTree523PartB.shifts c h

private theorem c0 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 0).take 16) ((TrimTree523PartB.shifts.drop 0).take 16) = true := by decide +kernel
private theorem c16 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 16).take 16) ((TrimTree523PartB.shifts.drop 16).take 16) = true := by decide +kernel
private theorem c32 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 32).take 16) ((TrimTree523PartB.shifts.drop 32).take 16) = true := by decide +kernel
private theorem c48 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 48).take 16) ((TrimTree523PartB.shifts.drop 48).take 16) = true := by decide +kernel
private theorem c64 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 64).take 16) ((TrimTree523PartB.shifts.drop 64).take 16) = true := by decide +kernel
private theorem c80 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 80).take 16) ((TrimTree523PartB.shifts.drop 80).take 16) = true := by decide +kernel
private theorem c96 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 96).take 16) ((TrimTree523PartB.shifts.drop 96).take 16) = true := by decide +kernel
private theorem c112 : Direct.passZip n w 56 Depot.table ((Adaptive.Support523.routes.drop 112).take 16) ((TrimTree523PartB.shifts.drop 112).take 16) = true := by decide +kernel

private theorem passAll : Direct.passZip n w 56 Depot.table support TrimTree523PartB.shifts = true :=
  (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 0 16 c0 (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 16 16 c16 (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 32 16 c32 (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 48 16 c48 (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 64 16 c64 (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 80 16 c80 (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 96 16 c96 (Direct.passZip_drop_split Adaptive.Support523.routes TrimTree523PartB.shifts 112 16 c112 TrimTree523PartB.passTail))))))))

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
