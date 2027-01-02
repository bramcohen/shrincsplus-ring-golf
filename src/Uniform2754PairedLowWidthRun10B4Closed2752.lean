import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 4 WidthRun10B5.result
def mask : Nat := (eval% MaskColumns.widthMask "WCpwPdr9e65Q&FS{kO2^Ls$VSLU^K&B4bY6O93+0$RlIX4BpnmN+>4S}zu^Q#Ulb#~+k3UVq`tUZP8&)*7C)!k_D(esk)4Jn?MqK;B^C%vyLe9OCha>mV6WYF3cmiGS_8iPQEO!0!w9V1<In&iGgAn^E9OYt^n7$CB#?h>$49BVtrgUc5)BIRn^i7$d!r0(=qnV?+Nqdh{?}|26hcR#JrV5915Bmxb3UEDQ}{dW)Rcxehl}i<V9{wKYPRxQ^lv^Pu}>x")
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
