import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B9.result
def raw := stage Profile17B9.data 17 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "AMVh;^{|*79BKMV9xRt70$NqEa`>f$Lt2fN`ol0Wlh^n9GAWmkkE7%01Zvumt!3??Rh6w4xI|vrLqG|tRJjDN-ghK$N|hGMo(;x!wJrXn|)qjhAlQr`*;$g1~17E8^c~v}1)f5dybDuvux-21#4BN(tKiY!v<w&42$MuyWrbN<n3J#}z")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits6))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
