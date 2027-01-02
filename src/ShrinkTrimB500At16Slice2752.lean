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

theorem r16 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 16 19 = true :=
  A (A (A (A (K 16 [0,1,2,3] (by decide +kernel)) (K 16 [4,5,6,7] (by decide +kernel))) (K 16 [8,9,10,11] (by decide +kernel))) (K 16 [12,13,14,15] (by decide +kernel))) (K 16 [16,17,18] (by decide +kernel))
#print axioms r16

theorem r17 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 17 18 = true :=
  A (A (A (A (K 17 [0,1,2,3] (by decide +kernel)) (K 17 [4,5,6,7] (by decide +kernel))) (K 17 [8,9,10,11] (by decide +kernel))) (K 17 [12,13,14,15] (by decide +kernel))) (K 17 [16,17] (by decide +kernel))
#print axioms r17

theorem r18 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 18 17 = true :=
  A (A (A (A (K 18 [0,1,2,3] (by decide +kernel)) (K 18 [4,5,6,7] (by decide +kernel))) (K 18 [8,9,10,11] (by decide +kernel))) (K 18 [12,13,14,15] (by decide +kernel))) (K 18 [16] (by decide +kernel))
#print axioms r18

theorem r19 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 19 16 = true :=
  A (A (A (K 19 [0,1,2,3] (by decide +kernel)) (K 19 [4,5,6,7] (by decide +kernel))) (K 19 [8,9,10,11] (by decide +kernel))) (K 19 [12,13,14,15] (by decide +kernel))
#print axioms r19

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
