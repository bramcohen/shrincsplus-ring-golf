import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 2 WidthRun19B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH1U?1U?+U3_H3v.v.U+_H+v+v'U/_H/v/v/U._H.v.v&U+_H+v+v'U._H&v&v&|K.|z`H&|B%"
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
