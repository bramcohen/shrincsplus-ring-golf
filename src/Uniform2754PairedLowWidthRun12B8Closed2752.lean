import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B9.result
def raw := trimStage Profile17B9.data 12 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'/'9$P9$O''$)P$#)8#)**##';$$P$*'$$#O$:#R#$#9$$#<.&&'&&%&$&;%%P%$%%(g''$#$8(#&&%9(gP(%$(g%%($((hP#(j(l''$)''$$Q'$$(O$$(*O#8*8#*#9$;R(#$#Q(#<V?)8#))**Q8*R*#*#B))*9P**#<W#F&&%&%&%%(P9($#%%($%$hO$#%(R0%0$R(#(i0(lV?''$*'$8Q9((#$$(#$#9**#<$$(($R(#<(UH%%0%8#(R0(#800#<%%T00T(mMk$(%((Q(($i((l?$(TMt(8Q00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B8
