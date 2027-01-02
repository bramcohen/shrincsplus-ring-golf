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

theorem r24 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 24 11 = true :=
  A (A (K 24 [0,1,2,3] (by decide +kernel)) (K 24 [4,5,6,7] (by decide +kernel))) (K 24 [8,9,10] (by decide +kernel))
#print axioms r24

theorem r25 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 25 10 = true :=
  A (A (K 25 [0,1,2,3] (by decide +kernel)) (K 25 [4,5,6,7] (by decide +kernel))) (K 25 [8,9] (by decide +kernel))
#print axioms r25

theorem r26 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 26 9 = true :=
  A (A (K 26 [0,1,2,3] (by decide +kernel)) (K 26 [4,5,6,7] (by decide +kernel))) (K 26 [8] (by decide +kernel))
#print axioms r26

theorem r27 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 27 8 = true :=
  A (K 27 [0,1,2,3] (by decide +kernel)) (K 27 [4,5,6,7] (by decide +kernel))
#print axioms r27

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
