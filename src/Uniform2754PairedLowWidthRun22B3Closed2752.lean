import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 3 WidthRun22B4.result
def mask : Nat := (eval% MaskColumns.widthMask "3;g;D5pXWv#R8T}vV*$Eczi%~|i9@k|AdRQpSGZw^&+ABi|$q>+QRZ4<*b}!0hoNYRTvjx{)|wXkahrjf3aXvp%|Od019<yYCm?*JxJrU}}F<k(S7U3QWxqBaGCF8NAA:j)Jd_2p!3R<yelu9c=2KbWFxe_yG!^g3LhmwB~i}1k$~quoHGo70H2v*eZrr")
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
