import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B5.result
def raw := trimStage Profile28B7.data 24 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "1L1iWMb$5H5N91n&L<1E)aVdO^FX&qQCm^FDJ}NftDLtOO<F9!Vk(2{o%gBj<MJ)gy9b#|8Q?JNXWmD6zV4480cSon}KP89}=Z7$4?Xi0__j}AKa1tSVCjrz*}={|LHeT*iy()m3^K}e&@#dIx_hpX0^hQNBXP7DU=&AL3z^HC@zac2G#!9+h+k3aI:Wd&y#YTI1w001{uEXK7b*:o@6r)%O!Wd)HDGW%0Q3bftr@i>TjF;B!A}7Xf?Ah!8GxQ>8XJ^dJ*AuP;5;4AS#%iJfi%P#;jj;W?NfS=FN|7Y`LkThbK;0$I2CuAVV}sEw_?2r<hJiEzJ+DXB2q)Y>W$*36`R6m&`VG)*Y!jDH{4Fq4$k<*<8qYHfrn;^g3et5Wj#cjQ7ft(tk@VY66B}!e@^8;vEoDzmhqSf`_!")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 fits7)))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B4
