import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B8.result
def raw := trimStage Profile28B7.data 19 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "z*|kOq~yRI)NCcxhy5Ac{IxfaUPqGH#AL2dePN1R5`HksW?p*9(OSKyu#-@2aOff?eWlM))u0RHUm`y?~)9o$^e_NGG*>TA)VnqF~SOR$*#rMjbiOKq(;anoS|nuNx0K&TPm5fg$H5CPE_a^8|GH%2S&@XbrmmQu~DSn(o^!+iNxP#D%u")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
