import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B7.result
def raw := trimStage Profile17B7.data 8 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "lW0zBnVv9`@j0ohd)3pbb0PFGcgmUnST<6mlK5}%K<%%M!adh5!s}CID0{6jK#35F{3LOEjB@Uyu=8h+~JztMPZ_c@VLX!@jZ!Y|NdP(<<Ur2&Fjj+&p5m!}%rea$D*JDPuJadzW~i*AyP=3sPt?dH;ci9X:L+fTWfa#kZy0k{&TSZybT76@jVAaMnQ6UzP%|V=%1^O!bKB|?X&0=+&mvpQ3R(Vj_d")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
