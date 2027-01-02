import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 28 9 9 WidthRun28B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+R9)'9$)/)#)8**++';$'8*'$9O$'Q#P$P#R$*#8..&'&:P>%$O%%$'8#'$9&;%8P$&%%gO%9g(P$%g(#%%$(%((g'8)''$8P9$'$$'$*$9#))*#*#9''$$'$9P#$8##$$($8#R#$#R##(Q)/)#)8**/O:O))*#)**#@)8*)*:)*#*#9)U**#W;&;%&%T8O%;(P#%$$(Q;$P(%$$((%%0%O((#O(#%((gQ(i'8*''$8P$'$:'$#$8(#**##*#9''$:(($$(#$#9P($(R##(#9((O;&&%;$V%%((%(#gP#O(gO0%8((Pg%i00#((Q%Ow$&%$8QgP$g#$g8($#<g$(%((O$$##(iV((OD%g(%%((P00%0P(%##(#i(n(8Q((g;O"
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
