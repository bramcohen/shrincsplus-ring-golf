import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 4 WidthRun16B5.result
def mask : Nat := (eval% MaskColumns.widthMask "LQ$eA%Fe&hw^mU#=2r~}cy$~l0*ChYDG=L%)cQT%0gX<1s56N:8VS{T9!W0GHL>?F<GTFe#w|{f;TaMx7y4*Amq{8WrhC!3+czEb{X_W*lqE@A~T@otFE{Hb4)>5CDnL$MhT*O__n1#oDO@vu=vy@@3;$dmj#q`p%LKidu;FAqCMZT%E2qvBM^NLTutX{PSv:$(;pSy}JBhD39*co+WBorfuW!0Hwyhi6MEm<JF*i_qHTzWg)h!6P82V*$X%tacs)XxmtJ?F`Psd?s=c$iHcd`v_{f2bWQVskN!OoVvEw_")
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
