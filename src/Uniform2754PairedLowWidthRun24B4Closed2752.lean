import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 4 WidthRun24B5.result
def mask : Nat := (eval% MaskColumns.widthMask "1L1iWMb$5H5N91n&L<1E)aVdO^FX&qQCm^FDJ}NftDLtOO<F9!Vk(2{o%gBj<MJ)gy9b#|8Q?JNXWmD6zV4480cSon}KP89}=Z7$4?Xi0__j}AKa1tSVCjrz*}={|LHeT*iy()m3^K}e&@#dIx_hpX0^hQNBXP7DU=&AL3z^HC@zac2G#!9+h+k3aI:Wd&y#YTI1w001{uEXK7b*:o@6r)%O!Wd)HDGW%0Q3bftr@i>TjF;B!A}7Xf?Ah!8GxQ>8XJ^dJ*AuP;5;4AS#%iJfi%P#;jj;W?NfS=FN|7Y`LkThbK;0$I2CuAVV}sEw_?2r<hJiEzJ+DXB2q)Y>W$*36`R6m&`VG)*Y!jDH{4Fq4$k<*<8qYHfrn;^g3et5Wj#cjQ7ft(tk@VY66B}!e@^8;vEoDzmhqSf`_!")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
