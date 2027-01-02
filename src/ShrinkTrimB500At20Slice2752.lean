import ShrinkTrimSlice2752
import Uniform2754RimArithmeticFusionLate34TrimTree500At0N184Closed2752
import Uniform2754RimArithmeticEndIntervalOnly34

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
private abbrev A := ClosedLate34.TrimTree500At0N184.answer
private abbrev B := (Cap.lookup 3 34 Early34.grid (0, 0))
private abbrev C (r : Nat) (hs : List Nat) := Direct.cells A B r hs = true
private theorem r20h0 : C 20 [0,1,2,3] := by decide +kernel
private theorem r20h4 : C 20 [4,5,6,7] := by decide +kernel
private theorem r20h8 : C 20 [8,9,10,11] := by decide +kernel
private theorem r20h12 : C 20 [12,13,14] := by decide +kernel
theorem r20 : Direct.row A B 20 15 = true := Direct.ca (Direct.ca (Direct.ca (r20h0) r20h4) r20h8) r20h12
#print axioms r20

private theorem r21h0 : C 21 [0,1,2,3] := by decide +kernel
private theorem r21h4 : C 21 [4,5,6,7] := by decide +kernel
private theorem r21h8 : C 21 [8,9,10,11] := by decide +kernel
private theorem r21h12 : C 21 [12,13] := by decide +kernel
theorem r21 : Direct.row A B 21 14 = true := Direct.ca (Direct.ca (Direct.ca (r21h0) r21h4) r21h8) r21h12
#print axioms r21

private theorem r22h0 : C 22 [0,1,2,3] := by decide +kernel
private theorem r22h4 : C 22 [4,5,6,7] := by decide +kernel
private theorem r22h8 : C 22 [8,9,10,11] := by decide +kernel
private theorem r22h12 : C 22 [12] := by decide +kernel
theorem r22 : Direct.row A B 22 13 = true := Direct.ca (Direct.ca (Direct.ca (r22h0) r22h4) r22h8) r22h12
#print axioms r22

private theorem r23h0 : C 23 [0,1,2,3] := by decide +kernel
private theorem r23h4 : C 23 [4,5,6,7] := by decide +kernel
private theorem r23h8 : C 23 [8,9,10,11] := by decide +kernel
theorem r23 : Direct.row A B 23 12 = true := Direct.ca (Direct.ca (r23h0) r23h4) r23h8
#print axioms r23
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
