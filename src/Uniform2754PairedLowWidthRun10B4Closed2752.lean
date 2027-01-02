import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B5.result
def raw := trimStage Profile17B7.data 10 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "WCpwPdr9e65Q&FS{kO2^Ls$VSLU^K&B4bY6O93+0$RlIX4BpnmN+>4S}zu^Q#Ulb#~+k3UVq`tUZP8&)*7C)!k_D(esk)4Jn?MqK;B^C%vyLe9OCha>mV6WYF3cmiGS_8iPQEO!0!w9V1<In&iGgAn^E9OYt^n7$CB#?h>$49BVtrgUc5)BIRn^i7$d!r0(=qnV?+Nqdh{?}|26hcR#JrV5915Bmxb3UEDQ}{dW)Rcxehl}i<V9{wKYPRxQ^lv^Pu}>x")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits6))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
