import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 5 WidthRun15B6.result
def mask : Nat := eval% MaskColumns.decMask "1++/++'+'+;R')'9$//)#/)8*++'+'9$P)P$$';$$#P$'$R$9#8.8+..&8O&.&Q9'&&%&$++'*'8$$&;%&Q$PgO%&%%($(P$%g(#&%g%(h++')'9$P9$O''$*P$()8#)**##''$'8$$(P*'$$(#$;#8'O($(P$$##(#9//)2/)9P)R9#)*922#<);*8O*#*8##P9h)**#*#9**g;..&9%&%&;R%;(P$&O$Q&%9Q$O$(#%%0%8#Q%(%(hO(8i++')'8$$';$Q$*'$$(#))*#*#9''$;#$8#$(#8P(T(#(#Q(#<&&%&%&%%$P90%(%%0P#gO%#%((gO0%8#(P(#0i00#(#:%O<(#n&$&%%$l$$h$#%((##$$##(#9g$$%(Q$##(#Q(O;(U?g%9((S0#O0%##(#900n#(R(("
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B5
