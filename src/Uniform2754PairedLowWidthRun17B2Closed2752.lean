import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B3Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 2 WidthRun17B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH1U?1U?+U3_H.v.v.U+_H+v+v'U/_H/v/v/U._H.v.v&U+_H+v'v'U&_H&v&v&U._||>%U&_|C%w"
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B2
