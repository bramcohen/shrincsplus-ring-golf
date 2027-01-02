import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B6.result
def raw := trimStage Profile17B7.data 7 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+''$O'8)P$#/))#)**##'9$'($Q*$$(##$9(#9'O#$Q$(#<.&&'&&%&$&;%%(O%$%%(g''$*$$(g&%:#(Q$%(#8%0($#R%(#(i(#='8)''$$P$'$$(O$8*O#8))*#*#9$9($R(#(#9((#(#:$OE//)2))**#):*R*#**h?))*9P**#<*#M8&&%&%&0%O%:((#%%0$0$hO%#%(R0%(S(#(i0m0(u'8*'$8P$9(##$8#$(h**#<$$(8R(#<(mH%%0%0%#(O0(0((#800#<W#=(UMk%(%(R(9P((l(#U(TMs0#(R0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B5
