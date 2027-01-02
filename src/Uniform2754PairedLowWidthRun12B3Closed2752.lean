import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B4.result
def raw := trimStage Profile17B7.data 12 8 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#+#+7O+W'#'..O.#.#)++O+#'#''P'R'S$S$O7O$P#--O-#-#-V&&O&#&#&''O'#'#'&&O&#&#&U%Q%#%O7S$S(h++O+#+#'S'O7O'#$#$))O)#)#*''O'#'#'S$#$7O$P(S(##((O(#8..O.#.#.V))O)#)#)#1O1#8))O)#)#)*P*#*#*)P)Q7O*#8Q:--O-#&#&7O&W%#%`7O%P$S/#(S(h((m++O+#'#+'P'P'$'Q$#$**O*#*#*''O'#$#'$$O$#(#(S$O7O(#8o&&O&#&#&S%#%7O%#/#(S%U/#/Q/i#//O(#JuP$k$#$($O$#(##l%#$((O(#8V~%h%%O%P%((O(#8V//O/#(#("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 4 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 4 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits3) fits7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B3
