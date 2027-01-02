import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 2 WidthRun12B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH+U?+U?+U._H.v.v&U+_H'v'v'U/_H/v)v)U._H&v&v&U+_H'v'v$U&_H&v%v%||||<%|9%v0v0"
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B2
