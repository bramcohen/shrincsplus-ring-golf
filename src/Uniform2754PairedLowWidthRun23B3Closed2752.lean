import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B4.result
def raw := trimStage Profile28B7.data 23 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "6_xdpL@T^U>>~hkQ7;%(OIeJ8p~;Vqi6->-5yzuei!(@h;~zqYtgr$^@#0(SJj2~cqUvtPWCm_RV?%N;FNslK5Z_U>PIsQJtjFI5w;61mwFt`lC{4pCb1n&#l$Sx<ll_aXI;~B8!u9d+5J#)|*rk@CfSAVJ(yKwywzJKQ1JkTgP0~0asRSCVFo10gkje;snSD6e}s*Mg_?E$^?x")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits6 fits8))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
