import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B5.result
def raw := trimStage Profile17B7.data 7 8 4 source
def mask : Nat := eval% MaskColumns.decMask "++'/+'8$P9$$#+'')'$P//)#)**##''$'$$(R*'#Q$($(#9P#$Q$(#<..&'&&%%(&;%gO%$%$((#''$#'$$g&&%8$#Q$(%#9%%#(#Sg(Q0#='8)''$$P$'$$((O$$*$(#8))*#*#9'$($((P$O#$i$(#<V?//)2)*8O)9O##))*#*#92#=))*8Q**#<W#F&&%&%8$Q9((#%%($%(h&%$#%i%%(%((S#(i0#=0(u''$*'$$(Q9(##$$(#$#9**#<$$(8R(#<(mV?%%0%%(R(00Q00#<%%T0(^M:&%$(m8#Qm((uMC%%O(Q00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
