import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 6 WidthRun15B7.result
def mask : Nat := (eval% MaskColumns.widthMask "5UwZ9Fpc&X?BBF;cMXGqjyl{l1ZSNC>))a_9T(oC%I+cWT~&wi;gZtFc}0OgyHn|T&B9D3$EGCK;fdyLSh78CV6YNEHM_&mSAh<HOBtG;d6i}?FtsyN6*U2rnJ4GXF0")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B6
