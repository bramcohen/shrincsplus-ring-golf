import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B4.result
def raw := trimStage Profile17B7.data 10 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "_%5yo!8HK!Q6(j@y`rnc1}W$ChwDt@6KeSZC#2&Ih;hO1)x:62oV_c%t+>F>cN%N|`cfLREXBa`1LB@2u2FuJX~Oq8(Kq7=xLuYr0v2~Fs:Zrc`h(+~%u8(D#K0w$sfuq`p3cHh:Xfc(5QSf>Ti;7*0pbGyTFglMVB@GL2O=$RKJ2`mv64J;|jfJ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
