import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 7 8 7 WidthRun7B8.result
def mask : Nat := eval% MaskColumns.decMask "++'/''$'*+':$$#''$)$$(O)8#)*#8''$'$$S#$#9$$#$#T<(#=&8'&&%%(O%&%&(g&%%$%$#(#''$#$$(g%:iOh(Q(#(jPt''$)$$($Q9#(#$$(#((#8**#<$$($((R#<(#^?)8#)*8P*:##*8#*#B*:Sl*mH&&%9($#%;#(P(9hP#(i%0#(#(SE(v''$*$$(O$:(#Q(#(#B$(T(#MA%%(%((P00#(#:(#=((TM|g9S#(j(l?(|K0("
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
