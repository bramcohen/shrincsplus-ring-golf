import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B3.result
def raw := trimStage Profile17B7.data 9 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "!(!=^&0PxCMM#~qqM?FhOFEKkDqQe(}2+!k+:cS#g=FhE(H(oNP4wP@%EE48R>6q+R3F$11o{Uan+8TA+w)*1mUm3W;uqttB~@qUKF^@`1=Wb)h")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  fits0
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
