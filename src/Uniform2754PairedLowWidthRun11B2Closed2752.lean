import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 2 WidthRun11B3.result
def mask : Nat := (eval% MaskColumns.widthMask ":8?Q>L?Uj)XlL9}uyd$2@P@_BkBMh%E;YwT!YPYDovIu9X?0ngZvP7+nNzkUi133%AH>TtCc5@bWfH7c+EV5m20e#odyahRCOO;E^Bk%3jqIr>~")
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B2
