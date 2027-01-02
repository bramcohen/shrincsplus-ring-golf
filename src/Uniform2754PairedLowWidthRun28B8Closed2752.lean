import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B9.result
def raw := trimStage Profile28B9.data 28 9 8 source
def mask : Nat := (eval% MaskColumns.widthMask "kAe^2e7y!WchOmhDlo(dbiJL)$ziiKF_S(G2g&TWh?EDkYF!(BSx_zj}dAK6pAk}nVd~Xdm|2d#Jql;qE+oLxA2LrkoU^`:4j%K+*M0Q}7U_`w8iKKM*bzufaz=p)&|xPf#yokWkmGXo^d^bAgJB|&2Cy|ygB5Xrp{_MQ`06`ss58edcRbQG?(Dw|v8|hhh9Wz~5%{{2gOtCswv@ukG_4P7tclbTn9")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 fits6))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
