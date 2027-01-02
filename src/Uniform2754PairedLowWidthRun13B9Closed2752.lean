import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 13 8 9 WidthRun13B10.result
def mask : Nat := (eval% MaskColumns.widthMask "2TD8WJ**o6yv7+k&a2v}|_Ol@zmJ@sB%{|zF_yRYF~@47ekgl+UicF1&O_|6N965adZ~n(tJoD<?:Ic)gD3{lQltDsIyTqG0xF>pD^K9H#;ARHeWvOw%3rbJeH:2@ApiD%")
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
