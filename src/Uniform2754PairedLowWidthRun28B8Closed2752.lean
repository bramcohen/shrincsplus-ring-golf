import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 28 9 8 WidthRun28B9.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)8**++'<P*P$$';$R$'$8#O$:##..&+..&8P.R9'&9%'+'*'8$$..&?$&%8$O%&U$&$%$(Q%$((#'+')'9$P>$*'$9))*#)**##';$8O$#'$$(#P9(R#$((##$$(#(#9//)2/)9P)R8*#)*9#2#<);*8O*#*8##P9#8**##*#T;&.&G%%&%8$P(P$Q&8%8P$&%%$(%;(8&O(%(8#%%(($(h'+'*'8$$P:P'$#'$8(**##*#9''$$'$<#$((##P8S(#$#9O##(Q&&%%&%9Q>$O(8P#%((gP90((O0#%iO((0(#R#(i((g;&.%$h$$iRg$#%((##$$##(#9&&%$%$(i(#(#9V((#<o&%%h((S0Og(#((#80%l%%((%(P00#k((O;O"
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B8
