import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B8.result
def raw := trimStage Profile17B7.data 11 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "r+4;F!y12!L~3+~~qfiGvGBerBRznwRc`^U2jO#yUJr!u6Vvi9~j2F&i{vp<cv*lGRktr|LGp+L8|4ZJfQ<}z%N=rN^0XFNKQnJGo1tW3W_GTpBnk>n~pPFYxo?0h=P&TXfaPSpGk(f{4tDKMH|m08ZapAZcgPt}Pnp")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
