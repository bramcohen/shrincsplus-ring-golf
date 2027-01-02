import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 12 8 4 WidthRun12B5.result
def mask : Nat := eval% MaskColumns.decMask "1++/++'8+;O$O')'8$$//)#/))**++'9$$#P*'$$*#''$'$$(#Q$'#$P$##$#9..&+.&8%P;%&8'O%$(++'*'$8(&;%Q%$&$%(#P8$#8O$(%((O%%(8i++')''$8P9O(''$*'$$(#))*#)#*##''$9((Q#$#(##$$($(#9'O#$Q$(#<//)2/))**P:O))*#)**##22#<)8*)**Q*#*#9V**#W;..&9%%$&&%R(P90(#P(&$$gP9((Q(%((g%%(8iP#S(l++')'$9+''$Q(''$#$($##))##*#9''$9(O$$(#$#9O##jQ;(#=&&%90(T(O%%((0(#8P#%iP(0(R##(i0(O;V?h$&$$((Q%$(#i#$#9$$##(m$R$g;$m(#x(%((P%(O#9g#<%0^(("
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
