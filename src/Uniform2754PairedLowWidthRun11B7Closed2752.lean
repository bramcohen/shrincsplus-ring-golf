import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 7 WidthRun11B8.result
def mask : Nat := eval% MaskColumns.decMask "++'/++''$P+'9$'8)O$$#)/)#)*8#';$$Q*'$$#O$:#P'$#$#9$$#<..&'&&%&$&;%%P%$%%h''$#'$$(#&&%&%%(gP$%$(g%%($((hP#(i%(l'8)''$$P$'$Q$8*$$#8))*#*#9'$:P$8#$#Q(#(#R$#<(#=//)2))**#);R*#**h?))*9P**##*iQ;*#F&&%&%&%%(P90O%%0$%$#(#O$#%((gO0%0$hO(#(i0(#(j%OE'8*'$8P$:(#$8#$(#8**#<$8($(R#<$g<(#F%;#(P0%00#800#<%%O(Q00#(#:((lMj&$(%$(P%P(h($g(i#(O;%UMs%(9P00"
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
