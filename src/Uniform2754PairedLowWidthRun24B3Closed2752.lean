import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B4.result
def raw := trimStage Profile28B7.data 24 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "NHv}xtO2s|}D8tqIa!>uK^jQrjEB`BSu{XdOIOQ`zN%@XK`*:)>QNFC^il}^k~)N0HteoDnNuN92H~h9%9b3!AMzFqR!X{54?QH7BCElh_JMrm4U5Vu`T!yzXg&8WQ#1yna:P#pzy2k9B:_^Gff7m87?Do6mMER2@(K4:WJJz5Kw|+{uJXJ+0GM`s~_eI!")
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
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits6 fits8))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
