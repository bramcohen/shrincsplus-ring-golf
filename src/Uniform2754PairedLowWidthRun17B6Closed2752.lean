import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B7Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 6 WidthRun17B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9R')'9$//)#/)8*++'+':P)P$$';$$#P$'$$*P$9#8..&+..&8P.&Q9'&&%&$'+'*'8$$&;%&%P$&%%gO%9($(P$%g(#%%h(h++')'9$+':$O''$*P$())*#)**##''$'8$8P#$8(#$;#8P#$(R#<//)2/)9P?#)*922#<);*8O*#**#8P9P**##*#T;.&<%&;%Q%;(P$&O$Q&%9$P$O$(#%%0%%$#Q$(%(hOg(i++')'8$$';$Q$*'$8#*8#*#9''$;($8#$(#8O((T##(#9((O;&&%&%&%%$P90%(%%0$O#(#O%#%((gO0%8#(P(#0i00#(#:0(g;(#o$&%%$l$$h$#%((##$$##(#9g$$%((O$$##(#9$(O;(U?h9(8U#0%##(#9(0n#(R(("
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
