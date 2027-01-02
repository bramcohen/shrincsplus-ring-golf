import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 14 8 10 (memo (fastFinish 14))
def mask : Nat := eval% MaskColumns.decMask "'8)''$'*P9$8O$*$$($#))*#*8##''$9($Q#$#9$$($(S##R(#=&&%'&&%$(P&%9(%8$%g(#''$#$((g%;((Pg%(h%0(8i%%(l(l''$*$$($#$;((P##((#8**O;$$($((R##(#9((O;V?))*#)**R:O**g*#B*8#*R#=VH&%:($#%S(P(9hP#(iP9S#(i((lV?''$#$$((#$:((#P##(#B$$(#(Q((#<(#M8%%((0(Q0O8P((g;V0U(#Ms#$jP(#q?(mMC00T(("
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B10
