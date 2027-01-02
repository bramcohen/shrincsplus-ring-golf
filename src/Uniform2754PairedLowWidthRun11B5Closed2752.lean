import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B6.result
def raw := trimStage Profile17B7.data 11 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "2ysf_n7Mep|=|lPrv!uniu{d(sY4-PLKAyhpqY(DPA!43eBPT6ch)cod}plAQ8sfIf#tPH^;3bGQI}VxdE*%Bo1nEJh=|u9>x|=v%r60@}*qFi(=0K_wvfR;FQg(2V)R;5@h<kK3+<>DllFu8Y{{RD=}J+?QjbL|@BqvFq@Y|7hZey&K3r-AWqyI7H(!eT)5uYrVnBqmNKWTUP#z8%")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
