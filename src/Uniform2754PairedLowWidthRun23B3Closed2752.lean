import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 3 WidthRun23B4.result
def mask : Nat := (eval% MaskColumns.widthMask "6_xdpL@T^U>>~hkQ7;%(OIeJ8p~;Vqi6:>:5yzuei!(@h;~zqYtgr$^@#0(SJj2~cqUvtPWCm_RV?%N;FNslK5Z_U>PIsQJtjFI5w;61mwFt`lC{4pCb1n&#l$Sx<ll_aXI;~B8!u9d+5J#)|*rk@CfSAVJ(yKwywzJKQ1JkTgP0~0asRSCVFo10gkje;snSD6e}s*Mg_?E$^?x")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B3
