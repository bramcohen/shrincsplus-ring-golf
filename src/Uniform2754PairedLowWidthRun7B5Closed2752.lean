import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B6.result
def raw := trimStage Profile17B7.data 7 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "OR~m6Wln(n#JACmZK?5-fXMxMdsVO7SxCk3Q38R2>j>O4h2UjYz*57_i&*RlkD`gmf&r%n*oP?;C19eqj*kS0KL46oDUTlFTV#<*Nx&%k_kLBYzxa&ro#m6&USr&!Y(9l6gT<3Hl#%qhVjeI(#1Ml=sbg%Ittnf+$mL-G`Ki%tahs!i@&8EH*AW|#t;3<bRPVpXi5&LVlWV`s_a7^E+U)E>Rc@g`1VWG<xp=%nPi3)13;9>")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits3)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B5
