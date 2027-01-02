import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 17)
def raw := stage Profile17B9.data 17 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "U)|d|%=}yo{I`PoJW^z(gLsI$jC+kMgmk2W6OBnZw&1<Jyh$W**wNiUeEv$MNB7Z|o;0!R0$1rb|fr`g{~ttbEllP@>2Kyu@9pI{q#DX{#B~Di(&9*WGzJOr|")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
