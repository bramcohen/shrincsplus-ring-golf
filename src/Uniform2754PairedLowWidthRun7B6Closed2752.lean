import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B7.result
def raw := trimStage Profile17B7.data 7 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "QbqbD8)p)A_jWoHWs@_*;cj~9#ukb}iMF4{u3x|qcSk0~LpJ(Z~p^<(NU?Mp%8h0C2:r0Lrc3P1FXSkH8{4|9XxZ1vYfXdxiY34?A0hpcfXAyW=S2R|wVVpB(Twh0nL?65NNrH66OoPzuUGe8aEsonAmr@MwO&LQtyE@v}H>Esn!v%{Wpw);")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B6
