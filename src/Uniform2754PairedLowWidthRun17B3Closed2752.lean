import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B4.result
def raw := stage Profile17B7.data 17 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "2E:*`)TJ>RF4p0x#`!U<8oaepkF_SdEicG17QlQHbN+}t0laRfD%W#Ut>QFL*{94;6fVfwVB{x`R6rH$1Hj=^ECgtC)Ybd_FAWiVNhB>KU0kAmS4S)JYoyQN$0P0bh{z64)J8By&Jl3s2Cqu2)nZprVsWFxPXd`j1#)3S1=(+7GQo9VR&;<6O!z!|;*Th>&NQM%L%n1tb5%gmw?un&Gtj")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 3 := by decide +kernel
theorem part5 : test raw offers 5 3 = true := P f5
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f2) f5) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
