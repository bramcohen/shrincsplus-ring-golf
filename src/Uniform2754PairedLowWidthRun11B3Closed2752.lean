import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B4.result
def raw := trimStage Profile17B7.data 11 8 3 source
def mask : Nat := eval% MaskColumns.decMask "11##1#+#+8O+W'#'//O/#)#)++O+#'#'8O'W$#$V8O$#(##..O.#.#.S&#&8O&Q''O'#'#'&&O&#&#&S%#%Q%P$%%Qg(Q(#9++O+#'#'Q'Q8Q$#$))O)#*#*''O'#$#$$P$R$Q(#(U#((O;//O/#/#/V))O)#)#)#2O2#9))O)#)#)**O*#*#*))T8Q9*#=..O&#&#&8T%P%#%#%&P&Z8O%P$S(##Q(i((l++O+#'#'8O'Q$R$#$**O*#*##''O'#$#$8O$#(##V((O;(#=&&O&#%#%%P%R%Q(#(]0O00O(#90(OMk&#&Sh$m#$O(#9k%#$#(O;(P(|j%#%8O%Q((O(#:U00P"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
