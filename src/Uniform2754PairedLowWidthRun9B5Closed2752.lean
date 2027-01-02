import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 5 WidthRun9B6.result
def mask : Nat := (eval% MaskColumns.widthMask "RvZb(?qo2w`Op@aTF$>d}w9h?Or>Xn%fGWcD7YUpNce6Y>N1w0OnIGR#PI5:(rDE|f1oZ0#3vMrowYS8cEYegH`SGWRm9Cc0wn4p1Gq*jVUX{je0I(;gL|M~Lyz1z}@>X6IjoQ5x(fEA7?O7MFR9)V+a<FCgR4=0W~pD6VLi?+zQ#B@yT1@k")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B5
