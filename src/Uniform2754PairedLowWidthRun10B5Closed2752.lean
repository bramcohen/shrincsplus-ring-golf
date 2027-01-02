import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 5 WidthRun10B6.result
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+Q$P)''$O//)#))**#+':$$Q*'$P''$'$$#8P9P$$(#;..&+&9$.&:%O&&%'P$('8*'$8#&&%&%&%$(P$%g(#%90i&%$(%(P%$#(j'8)''$8P9O(O$*$$($#))*#**#8''$9#(Q#$(#8$$($#:P#(Q(#=//)2)8**P9*8))*#)**##22#<))*:P**#*#9**#<V?&;%%$O%&%P(%;((#&&%(%$(g%;#(Q(%(h%0#(j%%(k(m'8)''$$(P$'$8#$'$#$$#8**#<'$9(P$$(#(#Q(#<(U?&%:((#%%0P#Q(9hP#(i%0#(#iPE(Uo&%$%$jR#i#(#9((#<%%(8Q((l(mH%%((0(Q0O(#9((#<(#U"
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
