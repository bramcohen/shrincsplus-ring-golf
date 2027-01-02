import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B8.result
def raw := trimStage Profile17B7.data 10 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$P9$O'8)P$#)8#)**##';$$P$*'$$#O$:#R#$#9$$#<.&&'&&%&$&;%%P%$%%(g''$#$8(#&&%9(R(%$(g%%($((hP#(i((l''$)''$$Q'$$(O$8*O#8))*#*#9$;R(#$#Q(#<V?/))#))**#):*R*#**h?))*9P**#<W#F&&%&%&%%(P9($#%%0$%$hO$#%(R0%0S(#(i0(lV?''$*'$8Q9((#$$(#$#9**#<$$(8R(#<(UH%%0%8#(R0(#800#<%U0(T(UMk$(%$R(9P((l?nMt(8Q0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
