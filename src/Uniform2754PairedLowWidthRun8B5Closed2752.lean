import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B6.result
def raw := trimStage Profile17B7.data 8 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+''$O'8)P$#//)#))**#';$$Q*'$$#O$:#P'$*$#9$$#<..&'&&%&$&;%%P%'%%(g'8*'$$(#&&%&%%(gP$%$(g%%($((hP8i0(l'8)''$$P$'$'(P$$*$$#(#))*#*#9$;S#$#Q(#(#T<(#=//)2))**#);R*#**#A))*9P**##*iQ;*#F&&%&%&%%(P9(%#%8$O#(Q#%(hO0%0$R(#(i0(#(jPE'8*'$8P$9((#$8#$(#8**#<$8(8R#<(gT#F%;#(P0%00#800#(#:%%(#(Q0(#(#TM@&g$%$(Og(($(h$g<((ThMI%%(9P00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
