import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B9.result
def raw := trimStage Profile17B9.data 14 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'/++''$P;$'8)O$$#)8#)*8#';$$Q*'$$#O$:#P'$#$#9$$#<..&'&&%&$&;R%$%%g(''$#'$$(#&&%&%%g(P$%$((#%%($((hO$(j%(l''$)''$$Q'Q($8*$$#8))*#*#9'$:#(#$8#$#9O#(#T<(#=)/)#))**O;R*#**h?))*9P**##*iQ;*#F&&%&8%%(Q%9(%8$%$#(#O$#%((gO:#(P(#%(h%0#(jP<(m'8*'$8(O$:(#$8#$(#8**#<$:(R#<$(T(#F%;((P0%0%#O00#<%%O(Q00#(#R(lMj&$(%$jP(#8$$g(i#(O;%$O(Q(#Mq%(9Q0##(#K("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
