import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B10.result
def raw := trimStage Profile28B9.data 25 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "2eFu|I~5H~cr>*Ua1-0<zpV4u)dKfRV7cRM*ryk|Jy&J7CX!F!Li_SgWM#a0&PC?UFel7VUNI}0IHU%2LS&Qe<u1X|sQa$WL#COOlifjFQ+A!RMLgw&(P-5f%CKt=i<2?1+DsX!a}SqY(7cSyi@PoKYxq(8`U&Pn}#`+ukcce8L5n_DyCEzQUvyb|v%UODa8alDWN<})wms")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 3 = true := by decide +kernel
#print axioms fits1
theorem fits4 : MaskColumns.fitsSlice mask raw 4 3 = true := by decide +kernel
#print axioms fits4
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits4 fits7)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
