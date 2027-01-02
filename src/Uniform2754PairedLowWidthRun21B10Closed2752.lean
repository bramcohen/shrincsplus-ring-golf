import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 21 8 10 (memo (fastFinish 21))
def mask : Nat := eval% MaskColumns.decMask "++')'9$';$Q$*'$8#))*#)**##''$'8$$Q#'$$##$;#8'O#$#9$$#<&8'&&%&$P9%%P%$%%g(''$#$8(#&&%:$(P(%$((#%%($0(hPgR(g(i''$*$9Q;($$(#O#8**##*#9$;((P(#$#9$(#((R$#<(#=))*#)*8Q*R*O#*#B))*9P**#<VH&&%;(V%%0(%$((#O$#%((gO0%8((P(#%(h%0#((i%%gR((l''$*$8(Q:O$$(#$#B$8($(R#<$(T(#F%%0%8(gQ0Q00##(i0%U0#(8Q(l(#|i$(%((Q(S($l?%%(#(Q(#uHg(9R##(#:(OD(("
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B10
