import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 7 WidthRun22B8.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#/)8*++'<P*P$$';$$*P$'$8#O$9#8..&+..&8P.R9'&&%&$'+'*'8$$.&:%&%&8$&%%gO%&%P(P$&g(O%g%$(g++')'9$P;$''$*'$8())*#)**##''$'8$8P#'$$(#'$:#R#$(#8$$##(#9//)2/)9P)R9#)*922#<);*8O*#*8##P9#8**##*#T;..&;%&;%Q%%&%8$P(P$(P&8%%$P$%8((%;((#P(%((gO(8i'+')'8$$'<Q$#'$$((*)*#*#9''$$'$8($8#$(#8P(T##(#T;&&%%&%8$Q:$%%0$O((#O%#%((gP9((P(#%iO#(8Sk((n&$h$jRg$#%((##$$##(#9h$%$j##(#kS((O;(#n%%g(8Q8Pg##(#90Ug(9P0(g;(("
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B7
