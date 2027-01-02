import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B4.result
def raw := trimStage Profile17B7.data 10 8 3 source
def mask : Nat := eval% MaskColumns.decMask "+1##+#+#+8X'#'#'//O/#)#)++O+#'#'8O'P$S$W#$$O$#9..O.#.#.S&#&8O&P%''O'#'#'&&O&#&#%S%g&%O%P(%R(S(i++O+#'#'8O'W$#$))O)#*#*''O'#$#$8O$P(S(##S9((O;//O/#/#/S)#)8O)Q#2O;))O)#)#)**O*#*##ZD&&O&#&#&V%%O%#%#%&&O&P$Q%P%8S(Q0#(g%0O(i(m'+O+#'#'8O'Q$P$#$#$**O*#*##''O'#$#$8O$#9Sh((OD&&O&#%#%8O%U0#(##Q%P(Q0P#(0O(i(#Mm&#&Sh$h%h(#(O(#9i%h(#(O;(UH%h%#%#%8Q0#(#(O<U(P("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B3
