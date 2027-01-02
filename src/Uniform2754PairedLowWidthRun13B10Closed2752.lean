import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 13 8 10 (memo (fastFinish 13))
def mask : Nat := eval% MaskColumns.decMask "'8)''$'*P9$$#O$*$$(O))*#**#8''$9((Q#$#9$$#$(T#R(#=&&%'&&%$(P&%9(%%$$%g(#''$#$((g%:$#gOh(h%0#(#:%v''$*$$((#$;R##((#8**O;$$(9R##(#9((O;V?))*#*8R9#8**g*#B**O*R#MA%;($U(P(9hP#(iP9Rg(i(m((u''$#$$(O$8($(#Q##(#B$$(#(Q(#=VH%%((0(P00#(8P((g;W#^Ml#(iR#q?((TMC00T(("
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B10
