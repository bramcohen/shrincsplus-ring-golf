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

theorem r12 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 12 23 = true :=
  A (A (A (A (A (K 12 [0,1,2,3] (by decide +kernel)) (K 12 [4,5,6,7] (by decide +kernel))) (K 12 [8,9,10,11] (by decide +kernel))) (K 12 [12,13,14,15] (by decide +kernel))) (K 12 [16,17,18,19] (by decide +kernel))) (K 12 [20,21,22] (by decide +kernel))
#print axioms r12

theorem r13 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 13 22 = true :=
  A (A (A (A (A (K 13 [0,1,2,3] (by decide +kernel)) (K 13 [4,5,6,7] (by decide +kernel))) (K 13 [8,9,10,11] (by decide +kernel))) (K 13 [12,13,14,15] (by decide +kernel))) (K 13 [16,17,18,19] (by decide +kernel))) (K 13 [20,21] (by decide +kernel))
#print axioms r13

theorem r14 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 14 21 = true :=
  A (A (A (A (A (K 14 [0,1,2,3] (by decide +kernel)) (K 14 [4,5,6,7] (by decide +kernel))) (K 14 [8,9,10,11] (by decide +kernel))) (K 14 [12,13,14,15] (by decide +kernel))) (K 14 [16,17,18,19] (by decide +kernel))) (K 14 [20] (by decide +kernel))
#print axioms r14

theorem r15 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 15 20 = true :=
  A (A (A (A (K 15 [0,1,2,3] (by decide +kernel)) (K 15 [4,5,6,7] (by decide +kernel))) (K 15 [8,9,10,11] (by decide +kernel))) (K 15 [12,13,14,15] (by decide +kernel))) (K 15 [16,17,18,19] (by decide +kernel))
#print axioms r15

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
