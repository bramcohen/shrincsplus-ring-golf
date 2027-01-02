import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 9 8 9 WidthRun9B10.result
def mask : Nat := eval% MaskColumns.decMask "+'')''$'*';$$#O$*$$#8))*#**P''$9S#$#9$$#(#T<(#=&&%'&&$$(P&%%(g%%$$%g(#''$#$(h%90iO(k%(lPt''$*$$#(O$:P$$##((#8**O;$$($((R#<(#^?))*#)**R9#8**g*#B**U#MA&%:((#%%0P#Q#(8hO(#(i%0#(jPE(v''$*$$(O$8($(#Q##(#B$(T(#MA%%(9P00#(#C((TM|g#(RgS#(l?(|K(("
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
