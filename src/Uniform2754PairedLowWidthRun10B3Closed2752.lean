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
def mask : Nat := eval% MaskColumns.decMask "+0##+#+#+7X'#'#'..O.#)#)++O+#'#'7O'P$S$W#$$O$#8--O-#-#-S&#&7O&P%''O'#'#'&&O&#&#%S%h&%O%P(%R(S(j++O+#'#'7O'W$#$))O)#*#*''O'#$#$7O$P(S(##S8((O:..O.#.#.S)#)7O)Q#1O:))O)#)#)**O*#*##ZC&&O&#&#&V%%O%#%#%&&O&P$Q%P%7S(Q/#(h%/O(j(n'+O+#'#'7O'Q$P$#$#$**O*#*##''O'#$#$7O$#8Si((OC&&O&#%#%7O%U/#(##Q%P(Q/P#(/O(j(#Mm&#&Si$i%i(#(O(#8j%i(#(O:(UG%i%#%#%7Q/#(#(O;U(P("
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
