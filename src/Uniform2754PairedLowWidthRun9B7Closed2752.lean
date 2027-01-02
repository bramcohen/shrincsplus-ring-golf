import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B8.result
def raw := trimStage Profile17B7.data 9 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "7{=5ELAc9pclE%|gK%?4Wkisu4_}Uv;G?AKVGHjRrI7`2zgoBYhD@$h}4yWoSh$9Ca*SazYI?Me#oeJLO`t|72q4MhX35;?|hs{yT!|ck4k@wr=-$TD5q~Y)r9*1Z@Vwvw{ei~5TWuDZuSBi;@#gpVy!P1M")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
