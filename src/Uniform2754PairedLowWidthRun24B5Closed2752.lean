import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B6.result
def raw := trimStage Profile28B7.data 24 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "<c!0uvsior;w2$SkO5<sbRxZ7@YnR#rE<BfEdV$?y(h&DeY;%RopuO3ceO:Z{$XXMBd4;$E7+Y~:geAM~&xvb3:W8#2B<THU5`jwCV)?)EWmHf`|m_jSRa`&Ui;eb|)?>vBL*VmlG72:5RWgmU}&~bMrlaZW*caa1SHU!iqRZW<BNNySqEhccUsD2R6EYd#=H)&+8<UA@=z#J62f2FcGV+#%}SqQD3HALYb$#Y8M&XSl%!15`CjOVLIXCU`LQxoVZ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
