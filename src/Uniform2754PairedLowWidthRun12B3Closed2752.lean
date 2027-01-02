import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B4.result
def raw := trimStage Profile17B7.data 12 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "5ava`R~OIaGF4Jxz*tX:Wr7MqMyDWhXFsQq:G^qSi!5lKr(n?42_gP6;BXI%Fe^M1Z9TX8J^U9zHcnB?~ku{q:{<l9WD{}CKMk#2xORQH0`6;nx|M8h|Gx~4FmN12|^Tg?rhcs(pO;g_PHW&pJ)$?05D*tMW69y%5=9CAW?*T{>XMX=vWzNmUC2s@r?Dw|nm6")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem broadOK : wideTest 12 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 4 := by decide +kernel
theorem part3 : test raw offers 3 4 = true := P f3
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f3) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
