import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 6 WidthRun19B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P9'Q')'://)#/)8*++'+'+'8P)'9$';$8P$'$8#O$9#8.8+..&8O&.R9'&9%++'*'8$$.&:%&%&8$P%$O%&%8gP$&h(&%g%$((#++')':P>$*O$8))*#)*8#';$8O$*'$8#'$:#(Q($((##$$##(#9//)2/)9P)R9#))*822#<);*8O*#*8##P9#P**#*#9**g;..&B%Q%%P%$P$&%%$Q&8%8P$%8$(%;((#P(%((gO(8i++')'9$P:$$''$*'$8(*)*#*#9''$$'$<#$((##P8(#Q(#(#Q(#<&&%&8%8PB((#P#%(S9O(O(#%(#8%0#(8Q%#k(n.&$&%8$iP$$g$#%$(##$$##(#9h$%$gPg(#iU((gD&&%%g$$(Q8(8g(#((#80%n(9P0(#<(("
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
