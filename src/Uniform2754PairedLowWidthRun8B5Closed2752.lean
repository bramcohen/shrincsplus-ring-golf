import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B6.result
def raw := trimStage Profile17B7.data 8 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+''$O'8)P$#//)#))**#';$$Q*'$$#O$:#P'$*$#9$$#<..&'&&%&$&;%%P%'%%(g'8*'$$(#&&%&%%(gP$%$(g%%($((hP8i0(l'8)''$$P$'$'(P$$*$$#(#))*#*#9$;S#$#Q(#(#T<(#=//)2))**#);R*#**#A))*9P**##*iQ;*#F&&%&%&%%(P9(%#%8$O#(Q#%(hO0%0$R(#(i0(#(jPE'8*'$8P$9((#$8#$(#8**#<$8(8R#<(gT#F%;#(P0%00#800#(#:%%(#(Q0(#(#TM@&g$%$(Og(($(h$g<((ThMI%%(9P00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem broadOK : wideTest 8 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 7 := by decide +kernel
theorem part2 : test raw offers 2 7 = true := P f2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
