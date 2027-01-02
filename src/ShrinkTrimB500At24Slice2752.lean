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
private theorem r24h0 : C 24 [0,1,2,3] := by decide +kernel
private theorem r24h4 : C 24 [4,5,6,7] := by decide +kernel
private theorem r24h8 : C 24 [8,9,10] := by decide +kernel
theorem r24 : Direct.row A B 24 11 = true := Direct.ca (Direct.ca (r24h0) r24h4) r24h8
#print axioms r24

private theorem r25h0 : C 25 [0,1,2,3] := by decide +kernel
private theorem r25h4 : C 25 [4,5,6,7] := by decide +kernel
private theorem r25h8 : C 25 [8,9] := by decide +kernel
theorem r25 : Direct.row A B 25 10 = true := Direct.ca (Direct.ca (r25h0) r25h4) r25h8
#print axioms r25

private theorem r26h0 : C 26 [0,1,2,3] := by decide +kernel
private theorem r26h4 : C 26 [4,5,6,7] := by decide +kernel
private theorem r26h8 : C 26 [8] := by decide +kernel
theorem r26 : Direct.row A B 26 9 = true := Direct.ca (Direct.ca (r26h0) r26h4) r26h8
#print axioms r26

private theorem r27h0 : C 27 [0,1,2,3] := by decide +kernel
private theorem r27h4 : C 27 [4,5,6,7] := by decide +kernel
theorem r27 : Direct.row A B 27 8 = true := Direct.ca (r27h0) r27h4
#print axioms r27
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct.B500
