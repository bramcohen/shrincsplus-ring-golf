import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 22 8 9 WidthRun22B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P++'<)''$8)/)#)*8#';$'$P*'$8#O$9(R*O$##$$(#$#9..&'&9$.&<%&&%$O%g''$#'$8(&&%&8%%$P$&h(%:g(#&%$(%((g%%(8i'8)''$8P9P$'$*$$((#*)*#*#9''$9($Q#$((##$$(9#R#(#9((#<)/)#))*8);R*#*8#@))**)**O**##*#9ZD&;%%$O%R:$%%((#&&%#%$S90$(%8(%((gO(9hP#(i0(l'8*'$9O$$R$O#$((##**#<''$9(O$$##(#9V((O;(#=%;0$(S(8O((0(#8P#(iP(0(Rl((O;V?&&%(%$$(#%O$Og#$g#(#9((#<i$i((g;VH%%(g(T0Q((#<V00"
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
