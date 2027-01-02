import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B6.result
def raw := trimStage Profile28B7.data 24 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "<c!0uvsior;w2$SkO5<sbRxZ7@YnR#rE<BfEdV$?y(h&DeY;%RopuO3ceO:Z{$XXMBd4;$E7+Y~:geAM~&xvb3:W8#2B<THU5`jwCV)?)EWmHf`|m_jSRa`&Ui;eb|)?>vBL*VmlG72:5RWgmU}&~bMrlaZW*caa1SHU!iqRZW<BNNySqEhccUsD2R6EYd#=H)&+8<UA@=z#J62f2FcGV+#%}SqQD3HALYb$#Y8M&XSl%!15`CjOVLIXCU`LQxoVZ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 2 := by decide +kernel
theorem part5 : test raw offers 5 2 = true := P f5
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f5) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B5
