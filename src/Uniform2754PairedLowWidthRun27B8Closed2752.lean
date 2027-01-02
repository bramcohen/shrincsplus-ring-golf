import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 27 9 8 WidthRun27B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')'9$//)#)8**++'<P*P$$';$R$'$8#O$9#8..&+..&8P&.&<'&&%&$'+'*'8$$&=%P$&%%gO%&U$&h(Og%$((#'+')'9$P;O'$*'$8())*#)**##''$'8$8P#'$$(#'$:(R#$((##$$##(#9//)2):P>*#)*9#2#<);*8O*#*8##P9#8**##*#T;&.&D%O%%&%8$P(P$(P&8%8P$%8$(%;(8P(%((gO(9h'+'*'8$$'<Q$#'$$((**##*#9''$$'$<#$((##P(O#Q(#$#R#<&&%%&%9Q=0(O((#O%#%((gP9(8O(#%iP9hP#(i((o$h$$iRg$#%((##$$##(#9&&%$%$h$%##(#9hS((#<q%g$((Q8(8g##(#9(U%%((%(P00l((O;O"
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
