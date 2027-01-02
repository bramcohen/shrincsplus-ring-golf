import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B4.result
def raw := trimStage Profile28B7.data 22 8 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#0#0V++O+#+#+..O.#.#.++O+#+#+`'P'#'#'7T-2O2#2#2S-P-O-P-++O+#+#+--O-#-#-&R&P&O&P&`++O+#+#+V''O'#'#'))O)#)#)++O+#+#+''O'#'#']$O$$O$P$.3O3#.#3..O.Q)R)#.11O1#1#1..O.#.#.))O)#)#)V*R*O7S*--O-#-#2U-&&O&#&#&W-O-P-&&O&P&V%R%P%O%P%+0O0#+#0++O+Q''O'#'#'*)O)#)#)'+O+#'#+$'O'P'7T$$O$#$#$V--O-#-#-&R&O%&O&#%#&S&O7T%%O%#%#%`//O/#(#(oVl&h$$O$#$#$&-O-i-$v&($O$#(#$Q(j&&j&hQ&Q%%O%#%hU%&&O&i&/k/p%((O(#7("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(22+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 22 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits4) fits6) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B3
