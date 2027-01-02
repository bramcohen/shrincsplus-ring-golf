import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B4.result
def raw := trimStage Profile17B7.data 13 8 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#+#+7O+W'#'..O.#.#)++O+#+#''P'#'P']$'$O$#$##--O-#-#-V&&O&#&#&'+O'#'#'&&O&#&#&]%#%Q%P$%%Q(h++O+#+#+S'#'7O'P$))O)#)#)''O'#'#'S$#$7O$Y(Q(#8..O.#.#.V))O)#)#)#1O1#8).O)#)#)*)Q*#*)U7O*#8V--O-#&#&7O&W%#%S&U%O%P%R%S(S(O/(O(j++O+#+#+'R'#'7O'#$#$**O*#*#*''O'#'#'$$O$#$#$V(P(#8(i:&&O&#&#&S%#%7O%#/#/S%#$U%S(#(//O(#8((OC&-O-pP$k$#$($O$#(##o((O(#8$$TG&&O&j%R%O(/O(#8((Tj/#(#("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B3
