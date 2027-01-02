import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B8.result
def raw := trimStage Profile17B7.data 10 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "Fe})|GzU2pJ?3#BX=i_(}>k?cY9iP@Da&cRgN?s?F9yhP^uYbtQ^F9Jrq8>vg}V:CjFAOeZ{lX+S6?c6<vZ170NbM3KD?0$n:#gX>uU$1qA|o~cKv7fu<_rW7AjS5c=fB3M{uF>4eN")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
