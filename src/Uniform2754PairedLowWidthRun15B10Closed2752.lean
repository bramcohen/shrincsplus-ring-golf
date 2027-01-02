import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 15 8 10 (memo (fastFinish 15))
def mask : Nat := eval% MaskColumns.decMask "'8)''$'$P9$8O$*$$($#))*#)**##''$9($Q#$#9$$($(T#$R(#<&&%'&&%%$P&%P(%8$%g(#''$#$((g%;((Pg%((gO(9hP#(i(m''$*$$($O$:P$$(#((#8**#<$$($((R##(#9((O;V?))*#)**R:O**##*#B*8#*Sg;*#M8&&%9($(%;((#O((0(hP#$iP(0(S#(i0(l(U?''$#$$((O$:(##$$##(#B$$(#(Q((#<VH%%($0(S9P((g;V0UnMl#$n#q?(mMC00O(Q(("
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
