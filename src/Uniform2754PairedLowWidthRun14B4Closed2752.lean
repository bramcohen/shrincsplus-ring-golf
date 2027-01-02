import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 4 WidthRun14B5.result
def mask : Nat := eval% MaskColumns.decMask "11+/++'81+:P++')+'8$//)#/))**++';$P)'$'$*''$'O$##+O$R'P$#9..&+.&9P.Q%P'&&%$$++'*'$'O.&:%%Q$&$%((&&%8$((#P$%(h&%((j++')'8$$P9$8''$*'$8#))*#)**##''$''$8Q#'($#O$($$(#P'(#$#9$$#<//)2/))**P)R)O#)**##22#</)9**O))*#*#9P8R*##R*P;..&:%%.&:%8&&%%&%%(#P(&$S:R$%($g%%(Ph&O#%i%%g(Q++')'8$$P8$9''$#P##))*#*#9''$$'$$Q(#$#9'$((R$$##(R(O;&&%%&%%$(Q80(#%%((%(#8&&$#%#(O%%0%%(#Qg%i%0#<%%T(#=..%$&$%(jO$Q(#%#(g$$##(#9&%$(l##(j$l((u&&%%&((Q0(%(#8%%##(#c0(O;("
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B4
