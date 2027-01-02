import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 26 9 8 WidthRun26B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')'9$//)#)8**++'<P*P$$';$$*P$'$8#O$9#8..&+..&8P&.&<'&&%&$'8*'8$$&=%P$&%%gO%:R$&g((&%g%$((#'+')'9$'=P$*'$8())*#)**##''$'8$8P#$8(#$;(R#$(#8O##(#9//)2)9*P>*#)*9#2#<);*8O*#*#9P9P**##*#T;&=%S%Q%%&%8$P(P$(P&8%8P$%8((%;((#P(%((gO(9h'+'*'8$$';$Q$#'$$((**##*#9''$$'$<#$(#8P(T##(#T;&&%%&%8$Q=0(O((#O$#%((gO:(8O(#%((gO#(8hPk((o$h$jRg$#%((##$$##(#9h$%$g#$%##(#9g(S((g;(#o%g(8Q8P0%##(#9(Ug((0(P((g;W"
def result := mkRes 26 mask raw
theorem ok : Ok 26 mask raw := ok_of 26 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 2)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
