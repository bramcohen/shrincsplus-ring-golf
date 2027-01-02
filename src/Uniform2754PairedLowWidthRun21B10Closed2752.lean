import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 21)
def raw := trimStage Profile28B9.data 21 8 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$';$Q$*'$8#))*#)**##''$'8$$Q#'$$##$;#8'O#$#9$$#<&8'&&%&$P9%%P%$%%g(''$#$8(#&&%:$(P(%$((#%%($0(hPgR(g(i''$*$9Q;($$(#O#8**##*#9$;((P(#$#9$(#((R$#<(#=))*#)*8Q*R*O#*#B))*9P**#<VH&&%;(V%%0(%$((#O$#%((gO0%8((P(#%(h%0#((i%%gR((l''$*$8(Q:O$$(#$#B$8($(R#<$(T(#F%%0%8(gQ0Q00##(i0%U0#(8Q(l(#|i$(%((Q(S($l?%%(#(Q(#uHg(9R##(#:(OD(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B10
