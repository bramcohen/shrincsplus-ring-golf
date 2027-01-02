import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B7Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 6 WidthRun17B7.result
def mask : Nat := (eval% MaskColumns.widthMask "z<:cD4!d#xjf)w;aWtz(L1JQz@m$4I)QNg3H#>nB4Z#VbS{pa(kC7(aN=d}g&W8OY;R^AgL~CJc#2$GaBbai(4AH7bBfRtGDY_%)ehe+vA;=N7|3<RTyv6C21{`q$3&>zjRpKCc}7a^r<Y|mTGM=V0m`J20Bp2VbZ7c%8*w&x!fp!EXJ$")
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
