import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 11 8 10 (memo (fastFinish 11))
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'U*$$#8))*#*#9'$:S#$#9$$#<V(#=&&%'%&g(P9(g%%($%g(#$8#$(h%%0%0iO(#(i0(#(j%Ot'$$*$$#(#$;R##(#9**O;$$(9R#<(#^?))*#**S9P**gD**TMC%;((P0%0%#O00#(8h%%(#(i%0#(#(S<(mV?$8#$((R(O#8($##(#B$(TMC%0(9P00#(#C((TM|%(#(RgS#(l?(|K((U"
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
