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

theorem r28 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 28 7 = true :=
  A (K 28 [0,1,2,3] (by decide +kernel)) (K 28 [4,5,6] (by decide +kernel))
#print axioms r28

theorem r29 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 29 6 = true :=
  A (K 29 [0,1,2,3] (by decide +kernel)) (K 29 [4,5] (by decide +kernel))
#print axioms r29

theorem r30 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 30 5 = true :=
  A (K 30 [0,1,2,3] (by decide +kernel)) (K 30 [4] (by decide +kernel))
#print axioms r30

theorem r31 : Direct.row ClosedLate34.TrimTree500At0N184.answer (Cap.lookup 3 34 Early34.grid (0, 0)) 31 4 = true :=
  (K 31 [0,1,2,3] (by decide +kernel))
#print axioms r31

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
