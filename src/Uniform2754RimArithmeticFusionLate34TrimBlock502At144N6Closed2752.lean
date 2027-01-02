import ShrinkTrim2752
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticScaleAdaptiveCompact502
import Uniform2754RimArithmeticFusionDepotLate34Closed2752

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimBlock502At144N6
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
open Adaptive.Support502

namespace P0
def z0 : Job := (Pool.frontPattern 2747,right2747)
theorem pass0 : Direct.pass n w 56 Depot.table z0 2 = true := by decide +kernel
def z1 : Job := (Pool.frontPattern 2749,right2749)
theorem pass1 : Direct.pass n w 56 Depot.table z1 3 = true := by decide +kernel
def batch : Adaptive.Support := [z0,z1]
def answer (c h : Nat) := Direct.single n w 56 Depot.table z0 2 c h + Direct.single n w 56 Depot.table z1 3 c h
theorem link : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) batch answer :=
  Direct.pair pass0 pass1
#print axioms pass0
#print axioms pass1
#print axioms link
end P0

namespace P2
def z0 : Job := (Pool.frontPattern 2750,right2750)
theorem pass0 : Direct.pass n w 56 Depot.table z0 3 = true := by decide +kernel
def z1 : Job := (Pool.frontPattern 2751,right2751)
theorem pass1 : Direct.pass n w 56 Depot.table z1 2 = true := by decide +kernel
def batch : Adaptive.Support := [z0,z1]
def answer (c h : Nat) := Direct.single n w 56 Depot.table z0 3 c h + Direct.single n w 56 Depot.table z1 2 c h
theorem link : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) batch answer :=
  Direct.pair pass0 pass1
#print axioms pass0
#print axioms pass1
#print axioms link
end P2

namespace P4
def z0 : Job := (Pool.frontPattern 2779,right2779)
theorem pass0 : Direct.pass n w 56 Depot.table z0 0 = true := by decide +kernel
def z1 : Job := (Pool.frontPattern 2783,right2783)
theorem pass1 : Direct.pass n w 56 Depot.table z1 0 = true := by decide +kernel
def batch : Adaptive.Support := [z0,z1]
def answer (c h : Nat) := Direct.single n w 56 Depot.table z0 0 c h + Direct.single n w 56 Depot.table z1 0 c h
theorem link : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) batch answer :=
  Direct.pair pass0 pass1
#print axioms pass0
#print axioms pass1
#print axioms link
end P4

def support := P0.batch ++ P2.batch ++ P4.batch
def answer (c h : Nat) := P0.answer c h + P2.answer c h + P4.answer c h
theorem certified : Chain n w 56 Depot.table (fun c h => c+h+Adaptive.loss (0,2) ≤ n) support answer :=
  Direct.append (Direct.append (P0.link) P2.link) P4.link
#print axioms certified
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.ClosedLate34.TrimBlock502At144N6
