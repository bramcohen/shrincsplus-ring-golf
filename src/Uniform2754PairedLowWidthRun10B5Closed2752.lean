import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B6.result
def raw := trimStage Profile17B7.data 10 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+Q$P)''$O//)#))**#+':$$Q*'$P''$'$$#8P9P$$(#;..&+&9$.&:%O&&%'P$('8*'$8#&&%&%&%$(P$%g(#%90i&%$(%(P%$#(j'8)''$8P9O(O$*$$($#))*#**#8''$9#(Q#$(#8$$($#:P#(Q(#=//)2)8**P9*8))*#)**##22#<))*:P**#*#9**#<V?&;%%$O%&%P(%;((#&&%(%$(g%;#(Q(%(h%0#(j%%(k(m'8)''$$(P$'$8#$'$#$$#8**#<'$9(P$$(#(#Q(#<(U?&%:((#%%0P#Q(9hP#(i%0#(#iPE(Uo&%$%$jR#i#(#9((#<%%(8Q((l(mH%%((0(Q0O(#9((#<(#U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
