import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticScaleAdaptiveCompact500
import Uniform2754RimArithmeticFusionDepotLate34Closed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At0N184
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def support := Adaptive.Support500.routes
private def shifts : List Nat := [0,0,1,1,0,1,1,0,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0,1,1,2,2,1,2,2,1,2,2,2,2,2,2,1,1,4,4,2,4,4,2,3,2,2,3,2,2,2,2,1,2,2,1,0,0,1,1,0,1,1,0,2,2,3,3,2,3,3,2,1,1,3,3,2,3,3,2,4,3,3,2,4,3,3,2,2,2,1,2,2,1,3,3,3,3,3,3,2,2,2,2,2,2,2,2,1,1,4,3,3,3,4,3,3,3,3,3,2,3,3,2,3,2,2,2,3,2,2,2,2,2,1,2,2,1,1,1,2,2,1,2,2,1,0,0,2,2,1,2,2,1,3,2,2,1,3,2,2,1,1,1,0,1,1,0]
def answer (c h : Nat) := Direct.answerZip n w 56 Depot.table support shifts c h

private theorem c0 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 0).take 16) ((shifts.drop 0).take 16) = true := by decide +kernel
private theorem c16 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 16).take 16) ((shifts.drop 16).take 16) = true := by decide +kernel
private theorem c32 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 32).take 16) ((shifts.drop 32).take 16) = true := by decide +kernel
private theorem c48 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 48).take 16) ((shifts.drop 48).take 16) = true := by decide +kernel
private theorem c64 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 64).take 16) ((shifts.drop 64).take 16) = true := by decide +kernel
private theorem c80 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 80).take 16) ((shifts.drop 80).take 16) = true := by decide +kernel
private theorem c96 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 96).take 16) ((shifts.drop 96).take 16) = true := by decide +kernel
private theorem c112 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 112).take 16) ((shifts.drop 112).take 16) = true := by decide +kernel
private theorem c128 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 128).take 16) ((shifts.drop 128).take 16) = true := by decide +kernel
private theorem c144 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 144).take 16) ((shifts.drop 144).take 16) = true := by decide +kernel
private theorem c160 : Direct.passZip n w 56 Depot.table ((Adaptive.Support500.routes.drop 160).take 16) ((shifts.drop 160).take 16) = true := by decide +kernel
private theorem c176 : Direct.passZip n w 56 Depot.table (Adaptive.Support500.routes.drop 176) (shifts.drop 176) = true := by decide +kernel

private theorem passAll : Direct.passZip n w 56 Depot.table support shifts = true :=
  (Direct.passZip_drop_split Adaptive.Support500.routes shifts 0 16 c0 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 16 16 c16 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 32 16 c32 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 48 16 c48 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 64 16 c64 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 80 16 c80 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 96 16 c96 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 112 16 c112 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 128 16 c128 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 144 16 c144 (Direct.passZip_drop_split Adaptive.Support500.routes shifts 160 16 c160 c176)))))))))))

theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n) support answer :=
  Direct.chainZip passAll

theorem ready : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n) Adaptive.Support500.routes answer :=
  certified

theorem transfer (target : Values)
    (e : ∀ c h, c+h ≤ n → c+h+Adaptive.loss (0,0) ≤ n → answer c h = target c h) :
    Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,0) ≤ n) Adaptive.Support500.routes target := by
  refine ⟨ready.safe, ?_⟩
  intro c h hc hd
  exact (ready.result c h hc hd).trans (e c h hc hd)

#print axioms certified
#print axioms ready
#print axioms transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimTree500At0N184
