import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B5.result
def raw := trimStage Profile17B7.data 16 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "LQ$eA%Fe&hw^mU#=2r~}cy$~l0*ChYDG=L%)cQT%0gX<1s56N:8VS{T9!W0GHL>?F<GTFe#w|{f;TaMx7y4*Amq{8WrhC!3+czEb{X_W*lqE@A~T@otFE{Hb4)>5CDnL$MhT*O__n1#oDO@vu=vy@@3;$dmj#q`p%LKidu;FAqCMZT%E2qvBM^NLTutX{PSv:$(;pSy}JBhD39*co+WBorfuW!0Hwyhi6MEm<JF*i_qHTzWg)h!6P82V*$X%tacs)XxmtJ?F`Psd?s=c$iHcd`v_{f2bWQVskN!OoVvEw_")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits5)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
