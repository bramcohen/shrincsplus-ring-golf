import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 16 8 10 (memo (fastFinish 16))
def mask : Nat := eval% MaskColumns.decMask "'8)''$'$P9$8O$*$$($#))*#)**##''$'$$($Q#O#8$$($(#S#$R(#<&8'&&%%$O%&%P(%8$%g(#''$#$Og%;((P$(%((gO(9hP#(i(m''$*$$($Q9P$$(#((#8**#<$$($((R##(#9((O;V?))*#)**R:O**##*#B*8#*Sg;*#M8&&%90$(%;((#O((0(hP#$T%0T#(i0(l(U?''$*$$((Q9(##$$(#(#B$$(8Q((#<VH%%0%0(#gO((P8((#<V0UnMk(#$gR9q?(mMC0%O(R("
def result := mkRes 16 mask raw
theorem ok : Ok 16 mask raw := ok_of 16 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
