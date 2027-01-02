import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B10.result
def raw := trimStage Profile28B9.data 24 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "z+!E1hjO*<`FHd!aMuoAvB48ivUeE%I(M?ryWY3&y8UPdPbVMij<q+MabF^~_ON&abYqJx41WP>)8?4YwB!g*3Iu:C7oygA!HWhaj4{aJZ}BOTpxd~}U%=zePGkNSKWen5H:GDBIbZ)x2b4H*IDfrx&);Zd!n?444fM8kH4I&4NRa}%L$")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits5))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
