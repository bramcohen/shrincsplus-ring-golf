import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 2 WidthRun25B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH1U?1U?1U3_H3v3v.U+_H+v+v+U/U4|94v/v/U.U3|9.v.v.U+U1|9+v+v+U._H.v.v&|||y`H&v&w"
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B2
