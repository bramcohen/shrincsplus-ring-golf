import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 22)
def raw := trimStage Profile28B9.data 22 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "31r;eM9j(2^pDP>+2+X(oS{ZdCC~<2uVBXztbc&FXd4SG;KyEay@Frp6JQ`}TLl9|jqpAMj6Jfs&?xkE-r0f~F?xbhihL6HkG~$$&l6cm4t@Ar<`QC~w!fG9rqjqUnN~tS!O2L2n*2*_X^;sRpA&zJU")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(22+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 22 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
