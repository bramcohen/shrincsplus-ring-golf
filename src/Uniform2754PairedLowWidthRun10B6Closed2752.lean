import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 6 WidthRun10B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+'P$'8)''$$#//)#))**#';$$Q*'$$#O$:#P'$*$#9$$#<..&'&&%&$&;R%'%&g('8*'$8#&&%&%%(R$%$((#%%($((hP8i%(l'8)''$$(O$'S$$*$$#(#))*#*#9'$:#(#$8#$(#8$(#(#:$$#<(#=//)2))*8/):O#))*#**#A))*9P**##*#T;*#F&;%%(O%&%%0O%8$O#(#&O#%$(g%%0%0%#(P(9h00#(j%(u'8*'$8(O$;#$8#$(#8**#<$:(R#<$(T(#F%;((P0%0%#O00#(#:%%(#(Q00#(#R(lM:&&%$%$j%(%(#8$%##(i((O;%U(#MA%%(9P00"
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B6
