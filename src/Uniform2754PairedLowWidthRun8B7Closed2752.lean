import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 7 WidthRun8B8.result
def mask : Nat := (eval% MaskColumns.widthMask "QbqbD8)p)A_jWoHWs@_*;^WhGS9LI+#mr&W`tajC;>6Xz*;8gU(ccjxs1xPw)=`n=eTqRMdL+Dj<twsY386Q;I4@(hXxzZ3$UahX5W~Xe@#kcrq(vV2A{jLt5XOT~DcO+?bnQIdcVtgukkz|@73!Qf`hriLoJCgg|tEzErK5{)jM|OJuZ_!J")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B7
