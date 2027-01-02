import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 13 8 8 WidthRun13B9.result
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$P;$'8)O$$#)8#)*8#';$$Q*'$$#O$:#P'$#$#9$$#<.&&'&&%&$&;%%P%$%%h''$#'$$(#&&%&%%(gP$%$(g%%($((hPk%(l''$)''$$Q'$Q$8*$$#8*)*#*#9$;R(#$#Q(#(#R$#<(#=)8#))**Q8*R*#**h?))*9P**#<W#F&&%&%&%%(P90O%%0$%$#(#O$#%((gO0%%$#(P(#(i00#(j%(l(m''$*'$8Q:(#$$(#$#9**#<$8($(R#<$(T(#F%;#(P0%00#800#<%%O(Q00#(#:((lMk$(%$(S$(h($g(i?%(TMt(9P00"
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B8
