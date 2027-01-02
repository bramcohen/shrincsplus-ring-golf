import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 6 WidthRun27B7.result
def mask : Nat := (eval% MaskColumns.widthMask "5ywWbCVA|h1f83gBaqmqSyidP:hv|<(zb{Vq|c_~FA7wdAmwvImfkMU%U<NV_aqF4KQ|t$eyvKEzm$tu`GJ?1T~|0jnSu69(dExkn%BZi_IIBjsM$=`U$5}ZI7eUJJoyAqzq;z1q*=8mUlXBJTIix{9aWg92~nJvXGv$K+;eq85#TXN((zDx=t^5~A#L|onUb&+t1>ULFxJW0Od|Enmzc%Cqf@r<HuH&DxdG)#y1&i;Saa*i2Sd?e=A*q9dAJLIxLW0msDi%=M")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
