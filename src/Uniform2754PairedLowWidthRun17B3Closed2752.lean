import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B4Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 3 WidthRun17B4.result
def mask : Nat := (eval% MaskColumns.widthMask "2E:*`)TJ>RF4p0x#`!U<8oaepkF_SdEicG17QlQHbN+}t0laRfD%W#Ut>QFL*{94;6fVfwVB{x`R6rH$1Hj=^ECgtC)Ybd_FAWiVNhB>KU0kAmS4S)JYoyQN$0P0bh{z64)J8By&Jl3s2Cqu2)nZprVsWFxPXd`j1#)3S1=(+7GQo9VR&;<6O!z!|;*Th>&NQM%L%n1tb5%gmw?un&Gtj")
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 3)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B3
