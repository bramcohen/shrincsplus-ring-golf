import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B5Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 4 WidthRun17B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/+8''P:O++')+'8$//)#/))**++'++'8$P)P$O':$$#++'$'$$##''$O*#8.8+..&8O&..&S'&8%$++'*+''$$..&:%Q$&%&g&&%&O%gP$&$%(Pg%((g++')+'8$P;$''$*'$8(//)#)**##+':$$(''$*'$$##P9(R($#P$$##O9//)2/)9P)U#)*)**22##2#9//):**))*#)**gP*U#*#9)*gR..&;%T%%&&%%&%%$(O&$&$%(P%&&%8Q$&$%(Q8$(gP(%(P%%(($i++')+''$$P:O''$*'$$(())*#*#9'8$'$$((O$#$#(##P8(#P$(#$#9$$##(Q&&%&&%8$P%Q(P$%$(##P#%(S9((P(#%i%%#((#9P#S(O;..&$h$$Oj($g$#%(h$$(#$#9h$%((O%%g$#9Qk$l$m&&%%h((S(##O(g#9%%##(k((%Qg##(R(O;(("
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
