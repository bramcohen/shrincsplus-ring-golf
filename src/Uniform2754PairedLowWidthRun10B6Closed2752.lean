import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B7.result
def raw := trimStage Profile17B7.data 10 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+'P$'8)''$$#//)#))**#';$$Q*'$$#O$:#P'$*$#9$$#<..&'&&%&$&;R%'%&g('8*'$8#&&%&%%(R$%$((#%%($((hP8i%(l'8)''$$(O$'S$$*$$#(#))*#*#9'$:#(#$8#$(#8$(#(#:$$#<(#=//)2))*8/):O#))*#**#A))*9P**##*#T;*#F&;%%(O%&%%0O%8$O#(#&O#%$(g%%0%0%#(P(9h00#(j%(u'8*'$8(O$;#$8#$(#8**#<$:(R#<$(T(#F%;((P0%0%#O00#(#:%%(#(Q00#(#R(lM:&&%$%$j%(%(#8$%##(i((O;%U(#MA%%(9P00"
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
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B6
