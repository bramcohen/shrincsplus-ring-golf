import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 2 WidthRun22B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH1U?1U?1U3_H3v.v.U+_H+v+v+U/U4|9/v/v/U._H.v.v.U+_H+v+v+U._H.v&v&||F.|cH&v&w"
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B2
