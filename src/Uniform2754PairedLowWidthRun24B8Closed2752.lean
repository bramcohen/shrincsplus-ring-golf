import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 24 8 8 WidthRun24B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9P'+')'9$//)#)8**++';$P*P$$''$'8$$#O'$'$$*P$9#8..&'.&9P?'O%%$'8*''$8&;%&%P$&%%gO%9g(P$%g(#%%g%((g'8)''$'$P9R$*$9#))*#)**##''$'8$8P#$8##$;#R#$#R##(Q//)2)9*P;*))*#)*8##2#<)8*)*9O*#*#9P8Q**##V;&;%&%X%;(P(&$%$Q;$P(%$$((%;((#O$(%((gO(8i'+'*'8$$';$Q$#$8(#**##*#9''$$'$8($$(#$#9P($(R##(#Q(O;&&%;$V%%0(%$(gO(#%((gO0%8((Pg%(h%0#((#Sk(p$&g$l$8g(#$((##$$##(#9g$$%((O$$##(#9V((ODh9(8U#0%##(#9(0n(9P((g;O"
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
