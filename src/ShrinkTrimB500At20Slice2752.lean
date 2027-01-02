import ShrinkTrimSlice2752
import Uniform2754RimArithmeticFusionLate34TrimTree500At0N184Closed2752
import Uniform2754RimArithmeticEndIntervalOnly34

/-! ShrinkTrimSlice2752.py, independent Trim checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

private abbrev C (r : Nat) (hs : List Nat) := Direct.cells ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) r hs = true
private abbrev A {r a b} (p : C r a) (q : C r b) : C r (a ++ b) := Direct.cells_append p q
private abbrev K (r : Nat) (hs : List Nat) (h : C r hs) := h

theorem r20 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 20 15 = true :=
  A (A (A (K 20 [0,1,2,3] (by decide +kernel)) (K 20 [4,5,6,7] (by decide +kernel))) (K 20 [8,9,10,11] (by decide +kernel))) (K 20 [12,13,14] (by decide +kernel))
#print axioms r20

theorem r21 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 21 14 = true :=
  A (A (A (K 21 [0,1,2,3] (by decide +kernel)) (K 21 [4,5,6,7] (by decide +kernel))) (K 21 [8,9,10,11] (by decide +kernel))) (K 21 [12,13] (by decide +kernel))
#print axioms r21

theorem r22 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 22 13 = true :=
  A (A (A (K 22 [0,1,2,3] (by decide +kernel)) (K 22 [4,5,6,7] (by decide +kernel))) (K 22 [8,9,10,11] (by decide +kernel))) (K 22 [12] (by decide +kernel))
#print axioms r22

theorem r23 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 23 12 = true :=
  A (A (K 23 [0,1,2,3] (by decide +kernel)) (K 23 [4,5,6,7] (by decide +kernel))) (K 23 [8,9,10,11] (by decide +kernel))
#print axioms r23

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
