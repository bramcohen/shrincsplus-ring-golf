import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 10 8 10 (memo (fastFinish 10))
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'$R$$*$$#8))*#*#9'$:S#$#9$(#<$$T(#=&&%'%&g(&%:(g%%($0i$8#$(P%%0%0S(#(i0m%U?$8*$$#(P($T##(#9**O;$(#(U<(#^?))*#**S9P**gD**TMC%;((P0%0%#O00#((i%%(#R00#(j0(|A$8#$(R((R($#E$(TMC%0(9P00#(#C((TM|%(#(R(#M#(|K(("
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B10
