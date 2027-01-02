import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B5.result
def raw := trimStage Profile17B7.data 8 8 4 source
def mask : Nat := eval% MaskColumns.decMask "+7.++''$O'+'8O'')O$$#..)#)**##+'9$$#''$*'$$#O$8#8''$#R$$#;--&'&&%%$-&9O(&&%$%$$(#''$#'Oh&&%8((Q$%((h%%($(jP#S(m+'')''$$#''$''$S*$$#7))*#*#8'$9R(#$#8$(#;$$T(#<..)1))*7.)8*7#))*#)#*h11#;))*7Q**##V:V>&&%&&%%$Q8/(#%%/$%(#7&&$#%j%%/%/(R(#(j/(m%U>'7*'$$(P$9#O$$#$#8**#;$$(($S#;$n(#E&%8$P%%(%/(Q/#;%%O(Q//O:/(TMj&%(%((kO#j%h(Q((O:%U(#M?%%(7R/#;(#U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
