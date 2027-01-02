import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B10.result
def raw := trimStage Profile17B9.data 16 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$)O$$#)8#)*8#';$$P$*'$$#O$:#P'$#$#9$$#<&8'&&%&$P9%%P%$%%h''$#'$$(#&&%9($(P(%$((#%%($((hPk%(l''$)''$$Q'$9($$(#O#8*8#*#9$;#(P(#$#9$(#(#R$#<(#=)8#)*8Q*R*)*#*#B))*9P**#<W#F&&%&%&%%(P90O%%0$%$#(#O$#%((gO0%8#(P(#$i%0#(j%(l(m''$*'$8Q:(#$$(#$#:*#<$8($(R#<$(T(#F%;((P0%0%#O00#<%%O(Q00#(#:((lMk$(%$(T(#8($g(i?%$O(QMt(9P00##(#K("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B9
