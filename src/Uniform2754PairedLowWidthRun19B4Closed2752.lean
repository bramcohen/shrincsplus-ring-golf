import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 4 WidthRun19B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/+9'P:''++')+'9/8#/)9++'++'9P)P$$P9$$#P$'$'**''$P$##33.+..&8.;R&'&9%++'*+''$$..&;%P'Pg&&%&&%%$(.&&$&$%((&&%$%i++')+'8$P'R'O)''$8//)#)**##++'9$8+''*'$$((''$9(##P('($Q(($#9/82/)9P)T)#)*)**22##2#9//):**))*#)**##P*U#*#9O#S..&&.&9Q:%&:%8$..&$P$O&:%%$&&%$&%%((P9((#P$%($g&%((%i+1')+''$'++''Q$'O*'$$($))*#)#*##++'8$9''$#'($##P8((Q(#$#9$$#S..&9%8.&%O%9&O90(#P(%($gP90(Q(%((g%%((0(#R#%iOg(l$.%&$$P%hOg$(&($##''(#$#9.h&$$Og(#%#9&h$Qg##(Q$$O;&g%&%%((&&%U((%#9P#U(%(P%%##(iZ;(("
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
