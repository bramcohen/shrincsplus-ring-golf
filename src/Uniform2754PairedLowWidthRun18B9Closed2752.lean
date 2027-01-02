import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 18 8 9 WidthRun18B10.result
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$'8)O$$#)8#)*8#';$$*P*'$$##O$9#R#$#9$$#<.&&'&&%&$&;R%$%%g(''$#'$$(#&&%&%8$(P$%g(#%%(PhO$($(Qh(i''$)''$$Q'Q($8#$$#8*)*#*#9'$:((#$8#$#9O#((T#R(#=)8#))**Q8*:)*#**h?))*9P**##*iQ;V?&&%&8%%$P;(%8$%$((#O$#%((gO:((P(#%(hO#(8S#(i((l''$*'$8(P;#$$(#$(#8**#<$:(R##(#T;((T?%;((P0P#O00##(#9%%(T0#(8P0OE(Uo&$(%$jP((##($l#(O;%%(#(Q((l(mH%%(9R#O#:(gD(("
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
