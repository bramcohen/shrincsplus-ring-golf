import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 17)
def raw := stage Profile17B9.data 17 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "U)|d|%=}yo{I`PoJW^z(gLsI$jC+kMgmk2W6OBnZw&1<Jyh$W**wNiUeEv$MNB7Z|o;0!R0$1rb|fr`g{~ttbEllP@>2Kyu@9pI{q#DX{#B~Di(&9*WGzJOr|")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
