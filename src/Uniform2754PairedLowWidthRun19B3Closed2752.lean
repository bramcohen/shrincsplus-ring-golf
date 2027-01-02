import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B4.result
def raw := trimStage Profile28B7.data 19 8 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#0#0V++O+#+#+..O.#.#.++O+#+#+]'#'7O'Y$-2O2#-#2--O-P-&R&O'+O+#+#+--O-#-#-&P&#&#&7d%#%++O+#+#+V''O'#'#'))O)#)#)'+O+#'#'7O'Z$R$#$7O$Q..O.#.#3U.)R)O#1O1#1#1..O.#.#.))O)#)#)V*P*#*#*7T--O-#-#-V&&O&#&#&fV%O%%O%P%U$++O+#+#0V''O'#'#'*)O)#)#)''O'#'#+$R$#$'R'#'$$O$#$#$V&-O-#&#-&&O&Q%%O%#%#%%&O&Q&T&%%O%P%](#(7O(#8-k-hV%&O&i&$$O$#$#$l&#-$k$#$o((O(s&&O&#&hU&%%O%i%(UlO&(/O/#(#(/U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
