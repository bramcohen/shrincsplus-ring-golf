import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B8.result
def raw := trimStage Profile17B7.data 7 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "TxE*9)UGWc-0x7@>c6^LkF0wVeYI<~AP1i_9UjT)QXC=#0NAYgB>|38sMrZ8Y7IL=s$o4M7*9dU}vh1+VP|065{!oHcIn?xxZws~dy!yT9`4?|uOKMRK)Zhx!mnpVJ%~J$a;jatDPXze(0mgs5KhOo{|1<LGD-aymNlt~~eXe>w}W<>i@>YTCC#zj!%")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
