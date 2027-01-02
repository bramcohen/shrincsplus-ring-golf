import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 3 WidthRun12B4.result
def mask : Nat := (eval% MaskColumns.widthMask "5ava`R~OIaGF4Jxz*tX:Wr7MqMyDWhXFsQq:G^qSi!5lKr(n?42_gP6;BXI%Fe^M1Z9TX8J^U9zHcnB?~ku{q:{<l9WD{}CKMk#2xORQH0`6;nx|M8h|Gx~4FmN12|^Tg?rhcs(pO;g_PHW&pJ)$?05D*tMW69y%5=9CAW?*T{>XMX=vWzNmUC2s@r?Dw|nm6")
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (M (K mask raw 0 3) (K mask raw 3 4)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
