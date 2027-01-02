import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B4.result
def raw := trimStage Profile28B7.data 20 8 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#0#0V++O+#+#+..O.#.#.++O+#+#+]'#'7O'Z-2O2#-#2--O-P-S&O'+O+#+#+--O-#-#-&R&#&7O&a%#%++O+#+#+V''O'#'#'))O)#)#)++O+#'#+''O'P'V$R$#$7O$Q..O.#.#3V)R)#.#1O1#1#1..O.#.#.))O)#)#)V*R*#*7O*Q--O-#-#-V&&O&#&#&fY%P%#%#%7T++O+#+#0V''O'#'#'*)O)#)#)'+O+#'#+$'O'#$#'7Q'O$$O$#$#$V&-O-#&#-&&O&Q%P%#%#%Q&P&7Q&O%%O%#%#%](#((/O(#8-k-hVj&i&$$O$#$#$n-$k$#$o($O(k(l(&&O&#&hU&%%O%i%/Un&(k(#(/T%#("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(20+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 20 raw enormous = true :=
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
theorem fits5 : MaskColumns.fitsSlice mask raw 5 3 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 3 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B3
