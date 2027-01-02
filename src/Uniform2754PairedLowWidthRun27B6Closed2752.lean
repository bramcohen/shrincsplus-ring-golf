import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B7.result
def raw := trimStage Profile28B7.data 27 9 6 source
def mask : Nat := (eval% MaskColumns.widthMask "5ywWbCVA|h1f83gBaqmqSyidP:hv|<(zb{Vq|c_~FA7wdAmwvImfkMU%U<NV_aqF4KQ|t$eyvKEzm$tu`GJ?1T~|0jnSu69(dExkn%BZi_IIBjsM$=`U$5}ZI7eUJJoyAqzq;z1q*=8mUlXBJTIix{9aWg92~nJvXGv$K+;eq85#TXN((zDx=t^5~A#L|onUb&+t1>ULFxJW0Od|Enmzc%Cqf@r<HuH&DxdG)#y1&i;Saa*i2Sd?e=A*q9dAJLIxLW0msDi%=M")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 fits7)))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
