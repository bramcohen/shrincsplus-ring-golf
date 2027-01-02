import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 12 8 8 WidthRun12B9.result
def mask : Nat := (eval% MaskColumns.widthMask "2Xp1sz%5Agwrmqr>94G&9G?q)I3V@(jk8yQg4Y>aaj?R%h_&=YM|nfhzuX7~n2s{:0p}o6QTx>V$xi{Ud3yR!zZNR6|^iwB~bkb}ec;gX>s39Utr4jZ}YdJ0iTRPdf58so")
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
