import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B7.result
def raw := stage Profile17B7.data 17 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "z<:cD4!d#xjf)w;aWtz(L1JQz@m$4I)QNg3H#>nB4Z#VbS{pa(kC7(aN=d}g&W8OY;R^AgL~CJc#2$GaBbai(4AH7bBfRtGDY_%)ehe+vA;=N7|3<RTyv6C21{`q$3&>zjRpKCc}7a^r<Y|mTGM=V0m`J20Bp2VbZ7c%8*w&x!fp!EXJ$")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
