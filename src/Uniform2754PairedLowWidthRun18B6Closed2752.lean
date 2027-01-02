import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 6 WidthRun18B7.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9R')'://)#/)8*++'+':P)P$$';$$*P$'$8#O$9#8.8+..&8O&.R9'&&%&%'+'*'8$$&;%&%P$PgO%&%%g(P$%g(#%%g%(h++')':P;$''$*O$8))*#)**##''$'8$8P#'$$(#$;#O'O#$(#8$$##(#9//)2/)9P)R9#)*922#<);*8O*#*8##P9#8*8#*#Rg;..&B%&%O%;$P$&O$(P&%&%%$P$%8((%;#(#P(%((gO(8i++')'9$'<$P$*'$8(*)*#*#9''$$'$8($8#$(#8P(T##(#Q(O;&&%&8%8P;$%%0$O((#O%#%((gP9((P(#%i00#(#:%Ok(#n&$&%%$$iRg$#%((##$$##(#9h$%$i$##(#9V((ODg%9(8U#0%##(#9Vg(9P((g;("
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B6
