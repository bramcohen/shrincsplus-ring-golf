import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 4 WidthRun11B5.result
def mask : Nat := eval% MaskColumns.decMask "1++/++'8++'++'8$P)''$$*//)#)*)*#++'9$$Q*'$$##''$9#T#Q$##R..&+.&8%P;$&&%'&%%$(++'*'$$(#&&%&&%%gP$&g(O%9(h&&$(%#(O%%g(i++')''$8+':O(''$*$$((#))*#)#9''$9(R#$#P$$#((#9P#S(O;//)2/))**P:O))*#)**##22#<))**)**R#*#9)*#S*P;*#=.&:%%$&&%O%8(P8$((#P(%($gP9((Q(%((g%%#((iP#R0(l++'*'$9'8$P((O$#$((##**##*#9''$8((O$$##$#9QjQ;(#=&&%90(O%:(##%%((0#9P#%S#((T#R0#=((T?h$&$$hP%(k#$i$$#<g(k$(g;(V#w((%(P%%O0#900#<((T0U("
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
