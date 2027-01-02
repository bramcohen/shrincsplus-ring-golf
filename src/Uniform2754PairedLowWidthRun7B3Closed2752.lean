import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B4.result
def raw := trimStage Profile17B7.data 7 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "HFYXgf#+_+2jqOQ~{eP%i5kGb`AJ1ctTng1GlA;AXd;`FDF|Otb6aP!or{kd>%gZdgNr&`b8rO<{nb9iN_^QVRN*cVte^(U$Be3oivaS?8l2yN=l3!|Jr!f0N@=1L(BKLDQCRU|<S4BxYK{(W%{@;ZtP`9h9Cw`M(}HEn(oYZapbQe+ca$oAlCnCuS*Gb*{SpDYN2hQ!&>dO{h9L:p>SQ4DbqA}#FO<`lx*:g_b*jXxyHR!wSEVff6c{PgRa~G}nQJb;`1U+F)oNoTGT1w^32@ig%5Y^BG}0AhOEOXVI|jBI9{8(0?akRDHBi;%}qGRsHl96Hs*La&30)$~fa5oVLVBT{#hi3=a=p+qYlI9_uE36WF(F~K3p(wY7!=mOj&W%)Z%<{4_u*Uz5oT&nw{<XFjy`w(KJ1B`4")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 5 = true := by decide +kernel
#print axioms fits0
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits5)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B3
