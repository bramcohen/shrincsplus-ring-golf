import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B5.result
def raw := trimStage Profile28B7.data 23 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "2Z~M2AWg^~u^%DbJHn6(@z>y0>~nBi_(MRJSe_aO|`?hXsn#@I?sJ:YL50hBg|@7#f^T$`;m>7{RR*hZ{vFQLuzl}wrHV?I}T0mYooc^mKF@5r)Mi!ol*):6=T=fT?0TLWSKi^U#d~!<N&TJRYo9}T3$Tze@iysKkOp2#_4{49M5R1twRzKh*!Hoj<JF9)Wsu3OCdZui$>{NY!O_E*H}}CpWJthqrMtEg&~ya(?G9kIWgT=2G=~sN~VoZ|$$S<u|%}S:#dr_f7VhT)%jEz)i~t~_fD:V#+3!fT)`qhqA1gUw49S>SnL|O!V+0aME5(q<$)ecX`?NwORwkNsu8C2$3r%kFr4O_wL}MUa8~ul>sP}RQKgx|R!myqqY;:tj_<9AvE>F<QF`Y=`>aB|V0")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem broadOK : wideTest 23 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 2 := by decide +kernel
theorem part5 : test raw offers 5 2 = true := P f5
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f5) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
