import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 8 8 8 WidthRun8B9.result
def mask : Nat := eval% MaskColumns.decMask "++')''$'*';$$#O$*$$#*#)8#)*#8''$'$$S#$#9$$#$#T<(#=&8'&&%$(O%&%&(g%8$%g(#''$#$((g%:iOl%(#(jPt''$)$$($O$:#(#$$##((#8**O;$$($((R#<(#^?)8#)**Q*9#8*8#*#B*8#*Sl*mH&%:($#%;#(P(9hP#(i%0#(#(SE(v''$*$$(O$:(#Q##(#B$$T(#MA%%(9P00#(#:(#=((TM|g#jRj(l?(|K0("
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
