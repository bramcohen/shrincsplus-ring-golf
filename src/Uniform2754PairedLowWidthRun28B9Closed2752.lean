import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B10.result
def raw := trimStage Profile28B9.data 28 9 9 source
def mask : Nat := (eval% MaskColumns.widthMask "7t<GS_oe%Zw|{Ur85H+Q(JkJS3?8R7;T=7wEndCw=JL4}nT~#~C!WD#L0plrj3zgQs8q85F*UMX@HXy6%@1sdUC9UJome}C|zF912?@ru6m1F!%)evB#$jO@>q0#K7!zVJ{~2#CI&|`W0maRD:D2syZ}8ZQ4U`%V4)Wvn7N&>aKb!57kExz62)UwnVXoC#qh3HcAYVnb2R|e6V>qCt8~r9w@zX);?")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits6)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
