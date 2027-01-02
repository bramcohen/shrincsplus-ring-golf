import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 22 8 10 (memo (fastFinish 22))
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*'$8#))*#)**##''$'8$$Q#'$$##$;#8''$#$#9$$#<&8'&&%&$P9%%P%$%%g(''$#$8(#&&%:$(P(%$((#%%($O#Rg((g%(g(i''$*$9Q;($$(#O#8**##*#9$;((P(#$#9O#((T#R(#=))*#)*8P)*R*)*#*#B))*9P**#<VH&&%;$U(%%0(%$((#O$#%((gO:((P(#%((g%0(9h%%g(i((l''$*'$8(P:(#$$(#$#:*#<$8($(R#<$(T(U?%%0%8((W00##(i%%U0(9P00g(i(#mUp$(%(jR##($l?%%(#(Q((g;VHg(9U#:(gD(("
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
