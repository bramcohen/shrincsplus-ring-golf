import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 2 WidthRun15B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH1U?+U?+U._H.v.v.U+_H+v'v'U/_H/v/v)U._H.v&v&U+_H+v'v'U&_H&v&v%||||||;%v0"
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B2
