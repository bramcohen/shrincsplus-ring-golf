import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 16 8 4 WidthRun16B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/+8''P9'8++')+'8$//)#/))**++'++'8$P)P$O':$$#++'$'$$##''$8#9.8+..&8O&..&S'&8%$++'*'8$$..&9%%Q$&%%g&&%9$(#P$&iOg%(h++')+'8$P;$''$*'$8#))*#)**##''$''$8(P#P##P9#R#$#(O$$##(#9//)2/)9P)P*Q#)*922##2#9//)8*9))*#)#*gP8#9O##R**O;..&;%S%8&&%%&%%$(P$&$%(Q&&%%$Q$&$%(#&%9(h&&$(O(O%%g(i++')+''$$P:O''$*'$$##))*#*#9''$$'$$(Q#$#(#Q(O9$$##V;&&%&&%8(P:$O%0$%((g&&%#S%9$R(#%#9%%#((T#R0(l..&$h$$OgP(g&$#j$$##$#9&&$$%(h%%##$l#j$$O;(m&&%%g$(S((##%%##0#9Q(j%((0Qi(Q0(O;(("
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
