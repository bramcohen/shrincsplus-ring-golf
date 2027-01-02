import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 4 WidthRun8B5.result
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+'9O'')O$$#//)#)**##+':$$#''$*'$$#O$9#9''$#R$$#<..&'&&%%$.&:O(&&%$%$$(#''$#'Og&&%9((Q$%((g%%($(iP#S(l+'')''$$#''$''$S*$$#8))*#*#9'$:R(#$#9$(#<$$T(#=//)2))*8/)9*8#))*#)#*g22#<))*8Q**##V;V?&&%&&%%$Q90(#%%0$%(#8&&$#%i%%0%0(R(#(i0(l%U?'8*'$$(P$:#O$$#$#9**#<$$(($S#<$m(#F&%9$P%%(%0(Q0#<%%O(Q00O;0(TMj&%(%((jO#i%g(Q((O;%U(#MA%%(8R0#<(#U"
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
