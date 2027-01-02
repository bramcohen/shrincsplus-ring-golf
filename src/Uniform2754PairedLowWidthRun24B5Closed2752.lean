import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 5 WidthRun24B6.result
def mask : Nat := (eval% MaskColumns.widthMask "<c!0uvsior;w2$SkO5<sbRxZ7@YnR#rE<BfEdV$?y(h&DeY;%RopuO3ceO:Z{$XXMBd4;$E7+Y~:geAM~&xvb3:W8#2B<THU5`jwCV)?)EWmHf`|m_jSRa`&Ui;eb|)?>vBL*VmlG72:5RWgmU}&~bMrlaZW*caa1SHU!iqRZW<BNNySqEhccUsD2R6EYd#=H)&+8<UA@=z#J62f2FcGV+#%}SqQD3HALYb$#Y8M&XSl%!15`CjOVLIXCU`LQxoVZ")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
