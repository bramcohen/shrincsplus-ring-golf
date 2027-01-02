import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B4.result
def raw := trimStage Profile28B7.data 18 8 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#0#0V++O+#+#+..O.#.#.++O+#+#+]'#'7O'Y$-2O2#-#-7O-Q&R&#&'+O+#+#+--O-#-#-&&O&#&#&`%P%#%#%++O+#+#+V''O'#'#'))O)#)#)'+O'#'#'7^$P$#$#$7S(..O.#.#.V)P)#)#)#1O1#1#1..O.#.#.))O)#)#)V**O*#*#*V--O-#-#-V&&O&#&#&fV%#%7O%W/#(++O+#+#+V''O'#'#'*)O)#)#)''O'#'#'$R$#$'T'$$O$P$S(h&-O-#&#-&&O&P&%%O%#%#%%&O&Q&T&%%O%P%S/O/P/#(#(7O(#8-k-hV%&m$$O$#$#$l&h$k$#$l%O((O(#8V&&O&#&#&V%%m(R/h%k%h(/O(#(#(/U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B3
