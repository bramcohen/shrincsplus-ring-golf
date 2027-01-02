import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 23 8 9 WidthRun23B10.result
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P++'<)''$8)/)#)*8#';$'$P*'$8#O$;Q*P##$8#$#9..&'&:P;%&&%$O%%$'8#'$8(&;%%$O%$&h(&%9$((#&&$(%((g%%(9h'8)''$8P9P$'$*$$((#))*#*#9''$9($Q#$((##$$($((#R#$#Q(#<)/)#))*8);R*#*8#@))**)**O**##*#9ZD&;%%$O%R8O$%%($(&O#%$$(#P90$(%8(%((gO((0(hP#(i%(l'8*'$9P$R$'$#$((##**#<''$9((#$$##(#9O(T(#<(#=%&%90$(%;0(P((0(#8P#$iP00(Sk0(#<(U?&g$%$$((S(8$g#(#9((#<h($i((#<VH%%((%((S0(#8((#<V00T("
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B9
