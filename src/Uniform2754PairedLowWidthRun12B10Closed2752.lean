import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 12 8 10 (memo (fastFinish 12))
def mask : Nat := eval% MaskColumns.decMask "'8)''$$*P9O#O$*$$#8))*#**P''$9S#$#9$$#(#T<(#=&&%'%&%$(P&%%0O%%($%$((#$8#$((g%%0%%g(P(k%0l%(u'$$*$$#(#$;R##((#8**O;$$(9R#<(#^?))*#**S9P**g*#B**TMC%;((P0P#Q(9hP#(i%0(9Rl(mV?''$#$$(O$8($(#Q##(#B$$T(#^H%%(9P00#(#Q(#=((U#M|#(Z#(l?((|J((U"
def result := mkRes 12 mask raw
theorem ok : Ok 12 mask raw := ok_of 12 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
