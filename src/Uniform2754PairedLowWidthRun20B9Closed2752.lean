import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 20 8 9 WidthRun20B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P?)O$$*)8#)*8#';$8P*'$$*#O$9#8P#$*P$$##(#9..&'&9$&;%&%O%$&%%$(''$#'$8#&&%&8%%$P$%g(#%:$(O&%$(%((g%%(8i''$)''$8P'R9*$$((#*)*#*#9''$9((#$8#$#9O#(8S#(#9((O;)8#))*8P9R*#**#A))*:O**##*iZD&&%&8%%$V%8$%%((#%&%#%$(g%;((P$(%((gO(9hP#(i((l'8*'$8(O$$R$8#$(#8**#<'$:(O$$##(#9V((OD%;((Y#(8hO(#(iP9Rl(#=w&&%(%$k$R$g#(#:(O;jQ((g;VH%%(g(T8P#(g<U(("
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
