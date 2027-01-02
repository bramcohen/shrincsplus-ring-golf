import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 5 WidthRun8B6.result
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+''$O'8)P$#//)#))**#';$$Q*'$$#O$:#P'$*$#9$$#<..&'&&%&$&;%%P%'%%(g'8*'$$(#&&%&%%(gP$%$(g%%($((hP8i0(l'8)''$$P$'$'(P$$*$$#(#))*#*#9$;S#$#Q(#(#T<(#=//)2))**#);R*#**#A))*9P**##*iQ;*#F&&%&%&%%(P9(%#%8$O#(Q#%(hO0%0$R(#(i0(#(jPE'8*'$8P$9((#$8#$(#8**#<$8(8R#<(gT#F%;#(P0%00#800#(#:%%(#(Q0(#(#TM@&g$%$(Og(($(h$g<((ThMI%%(9P00"
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
