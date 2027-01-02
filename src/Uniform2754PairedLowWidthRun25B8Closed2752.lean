import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 25 8 8 WidthRun25B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9P'+')'9$//)#)8**++'<P*P$$';$$*P$'$$*#O$9#8..&'..&8P?'O%%$'8*''$8&;%&%P$&%%gO%:$(P$%g(O%g%((g'8)''$'$P9R$*$9())*#)**##''$'8$8P#$8##$;#R#$#R##(Q//)2)9*P>*#)*8##2#<):*9O*#*#9P9P**##*iQ;&=%S%Q%;$P(&O$(P&P%$P$%8((%;((#P(%((gO(8i'+'*'8$$';$Q$#$8(#**##*#9''$$'$8($8#$#9P($(R##(#Q(O;&&%;$V%%0(%$(gO$#%((gO:((P(#%(h%0#(8Q%l(p$&g$jRg(#%((##$$##(#9g$$%$(O$$##(#iU((ODh9(8V0%##(#9(Ug(9P((g;O"
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B8
