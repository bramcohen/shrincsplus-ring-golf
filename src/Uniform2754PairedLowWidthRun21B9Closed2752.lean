import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 21 8 9 WidthRun21B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P?)O$$*)8#)*8#';$8P*'$8#O$9(*Q*$*#8$$##$#9..&'&9$&;%&%O%$&%%$$''$#'$8(&&%&8%%$P$&g(#%:gO&%$(%((g%%(8i'8)''$8O$'R$O*$$((#*)*#*#9''$9($#$8#$(#8O(9R##(#9((O;)/)#))*8);R*#*8#@))**)**O**##*#9ZD&&%&8%%$V%8$%%((#&&%#%$Q%:($(%8(%((gO(9hP#(i((l'8*'$9O$$Q($8#$((##**#<''$9(O$$##(#9V((OD%;($(T(#O(9#8P#(iP(0(Rl((O;w&&%(%$$(#h$Oh$%##(#9((O;i(Q((g;VH%%(g(T0Q((g<U0("
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
