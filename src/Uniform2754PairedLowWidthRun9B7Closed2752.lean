import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B8.result
def raw := trimStage Profile17B7.data 9 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$P9$O''$)P$#)8#)**##''$'$'($Q*$$#8$$($(#9'$$#$Q$(#<.&&'&&%&$&;%%(O%$%%(g''$#$$(g&%:((Q(%(h%%((#T#(i(#=''$)''$$Q'$$(O$$(*O#8*8#*#9$$($($S#(#9((#<$U?)8#))**Q8*R*#*#B))*8Q**#<VH&&%&%%0$O%:((#%%($0(hO$#$S(%(T#(i0#=((u''$*'$$(Q9(##$$(#$#9**#<$$(8Q((#<(mH%%0%0%R(0((P0(#<00U#=(UMk$(%(k9P(m?((TMs0O(Q0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
