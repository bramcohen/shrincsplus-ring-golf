import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 15 8 10 (memo (fastFinish 15))
def mask : Nat := (eval% MaskColumns.widthMask "2OD03^X!A3wCn0P|k~#px+d+*=jvn$a6x(W0mCZp%RK!y:*cdeB5fHskK021KUDkX*JDV3wa~W$Fz$8O(;KpjO@e`M0hOl9vK1}Yj(R;vyp${vUW78a&WFyUy<}:@Q2pHO")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
