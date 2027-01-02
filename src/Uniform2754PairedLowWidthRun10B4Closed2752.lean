import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 4 WidthRun10B5.result
def mask : Nat := eval% MaskColumns.decMask "1++/++''$++'++'S)''$$#//)#)*)*#++'9$$Q*'$$##''$9#R*$#Q$#<..&'&9$P9%%$&&%'&%%g'8*'$$(#&&%&%8gP$&i&%($%(hO$(%i%%l++')''$$(';O#O$*$$(##))*#*#9''$9(R#$#9$$#((T#S(l//)2)8**P9*8))*#)**g22#<))**)**Q##*i)*T*P;*#=&;%%(O%O%%$Q$%$(gP#%(Q%9$#Q((%i%0#(#R%g(Q(m++'*'$8(''$$P(#P#$#h**##*#9''$8(P$$##(iQ;$(Tn&&%9((#%%0O0#8O#((#R(#T#(U<(#^?h$%$$T((i(#j$$#<h#j((uH&%((%(P%%#((#9((#<V0("
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
