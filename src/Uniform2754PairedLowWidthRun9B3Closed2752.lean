import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B4.result
def raw := trimStage Profile17B7.data 9 8 3 source
def mask : Nat := eval% MaskColumns.decMask "++##+#+#+V'P'#'#'..O.#)#)++O'#'#'7S$S$##Q$Q$$O(#8--O-#-#&S&O7O&#%#%''O'#'#$&&O&#%#%U$%%O%#/#(S(h%(m++O+#'#'7O'U$#$#$))O)#*#*''O'#$#$7O$P#S8Q(Q(#<..O.#.#.S)#)7O)P*#1O:))O)#)#*7O*#*hS9PC&&O&#&#&U%7O%#%#(%&S$%%S/S(h%/O/j/(O(s'+O'#'#'7R1$7O$#$#$**O*#8''O$#$*(($O(#8$UG&&O&#%#%7O%O*/7O/#8%%O%#(P/O/#8((mMsPk(%O$#(h#(O(#8%%O%#(O>(~7%%O%h*/S((#G(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
