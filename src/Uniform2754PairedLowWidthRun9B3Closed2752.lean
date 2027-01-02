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
def mask : Nat := eval% MaskColumns.decMask "++##+#+#+V'P'#'#'//O/#)#)++O'#'#'8S$S$##Q$Q$$O(#9..O.#.#&S&O8O&#%#%''O'#'#$&&O&#%#%U$%%O%#0#(S(g%(l++O+#'#'8O'U$#$#$))O)#*#*''O'#$#$8O$P#S9Q(Q(#=//O/#/#/S)#)8O)P*#2O;))O)#)#*8O*#*gS:PD&&O&#&#&U%8O%#%#(%&S$%%S0S(g%0O0i0(O(r'+O'#'#'8R2$8O$#$#$**O*#9''O$#$*(($O(#9$UH&&O&#%#%8O%O*08O0#9%%O%#(P0O0#9((lMsPj(%O$#(g#(O(#9%%O%#(O?(|9%%O%g*0S((#H(("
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
