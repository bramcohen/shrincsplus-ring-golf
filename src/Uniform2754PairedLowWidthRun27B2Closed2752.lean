import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 2 WidthRun27B3.result
def mask : Nat := eval% MaskColumns.decMask "1#=VH1U?1U?1U3_H3v3v3U+_H+v+v+U4_H4v/v/U3_H3v.v.U1_H1v+v+U._H.v.v.e||y&_H&v&v&"
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
