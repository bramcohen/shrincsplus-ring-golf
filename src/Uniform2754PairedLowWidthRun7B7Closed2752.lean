import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 7 WidthRun7B8.result
def mask : Nat := (eval% MaskColumns.widthMask "TxE*9)UGWc:0x7@>c6^LkF0wVeYI<~AP1i_9UjT)QXC=#0NAYgB>|38sMrZ8Y7IL=s$o4M7*9dU}vh1+VP|065{!oHcIn?xxZws~dy!yT9`4?|uOKMRK)Zhx!mnpVJ%~J$a;jatDPXze(0mgs5KhOo{|1<LGD:aymNlt~~eXe>w}W<>i@>YTCC#zj!%")
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
