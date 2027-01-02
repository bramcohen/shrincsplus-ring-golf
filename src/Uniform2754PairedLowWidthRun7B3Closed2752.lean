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
def mask : Nat := eval% MaskColumns.decMask "++##+#+#'S'1$''O'O#$).O)#)#*''O'#$*(T##'$O$#(O$R8$(O:--O-#&1%&&O&1%*/R#O(''O'#$O&&O%#/(#&%Q(h%P/#8Q(Q(#<''O'#'1$S$*($$O$O#(*)O*#*##'$O$#(O$V(O(j(PC..O.#)1*))O)1**#R#P>))1#**P**h*#R*#L&&O&#%*/O1#%*/(5%%h%#/##S(Q*#/#8OhR//O:(w''O'1$*(Oh$*((#$$h$#(h#*O*#8$$h(Q#(h:(UG%%O%#/(5O*#/#5##//h(#8ZMF&&i*n(i((m>h(~G%%*#/(P//("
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
theorem part0 : test raw offers 0 5 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B3
