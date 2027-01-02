import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B4.result
def raw := trimStage Profile17B7.data 13 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "5ava`R~Qtl$=`Cf!t=Gc1@bf0}eyJ|=`oD5ftjSbCwf*n(&Kc=mkA3n(slc{e8o>wU?@A0u_q?V5gV}OKNu:VX0)5}xq6~2K71yH2s}pXb66qvSMl0={+^BR(_aS:MSvpAjTs3e93Py^>6HaI!o5^J;7Sxm^qS?p#{xk}7lcBu4dAPSip=LX*SXeu%8&X2#E6")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
