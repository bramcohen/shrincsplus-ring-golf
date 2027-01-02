import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 3 WidthRun10B4.result
def mask : Nat := (eval% MaskColumns.widthMask "_%5yo!8HK!Q6(j@y`rnc1}W$ChwDt@6KeSZC#2&Ih;hO1)x:62oV_c%t+>F>cN%N|`cfLREXBa`1LB@2u2FuJX~Oq8(Kq7=xLuYr0v2~Fs:Zrc`h(+~%u8(D#K0w$sfuq`p3cHh:Xfc(5QSf>Ti;7*0pbGyTFglMVB@GL2O=$RKJ2`mv64J;|jfJ")
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
