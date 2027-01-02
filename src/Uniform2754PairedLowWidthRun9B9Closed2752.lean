import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 9 8 9 WidthRun9B10.result
def mask : Nat := (eval% MaskColumns.widthMask "Gmd&:kL*Wc7itxU%{ldFgqI1^7lOiy^l@4i:hYxp+U~s1YKW1)4Sk})rI!c^lBR(l?UJM67$mg1g`~Twar%$9*)EqFS!`&Im3_yXnM@XiF:(a<5O{&5W33QKUiFZ8*E1dXz}GIi1A4cq0Ta`D")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
