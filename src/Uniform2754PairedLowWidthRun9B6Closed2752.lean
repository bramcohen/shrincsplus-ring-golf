import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B7.result
def raw := trimStage Profile17B7.data 9 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+'9$'8)O$$#//)#))**#';$$Q*'$$#O$:#R#$#9$$#<..&'&&%&$&;%%P%$%%(g''$*'$$(#&&%&%%(gP$%$(g%%($((hP8i((l'8)''$$(O$'$P#$8*$$#(#))*#*#9$;S#$#Q(#(#TE//)2))*8);O#O*#**#A))*9P**#<W#F&&%&%&%%(P9(%#%%0$%$#(P%#%(hO0%0$R(#(i0(lV?'8*'$8P$9((#$8#$(#8**#<$8(8Q(#<(UH%;#(P0%00#800#<%%O(Q0(#(#:(mMl$%$(Q(($(h((l(#=hMz(9P00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B6
