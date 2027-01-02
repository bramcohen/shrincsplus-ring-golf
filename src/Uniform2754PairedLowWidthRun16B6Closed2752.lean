import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B7.result
def raw := trimStage Profile17B7.data 16 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "4)=!2{>0hhW0VmC5YD1hi}J~?xb2^xL!:T|R!?Cs~@K5+(uKK!lmXR5ic|Sl5#`A`8!bMQ@hpDmCw>oML06p5:EJSJodg$V=DPu85n^_uB*8%?de*S2)rHG$|wp#QE`@A?eqfzuK*g)$GJR2?pkp@5b_u!0OY9oT!$YU~J%;b`)9iS9lO%!o0r>nbJ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 3 := by decide +kernel
theorem part3 : test raw offers 3 3 = true := P f3
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
