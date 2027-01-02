import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 2 WidthRun10B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH+U?+U?+U._H.v&v&U+_H'v'v$U/_H/v)v)U.U&|9&v&v%U'_H'v'v$U&_H%v%v0|||y%_|C0"
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B2
