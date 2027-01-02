import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 23)
def raw := trimStage Profile28B9.data 23 8 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$#))*#)**##''$'8$8P#'$$##'$:#P'$#$#9$$#<&8'&&%&$P9%8O%$%8$(''$#$8(#&&%;(P(%g(#%%($O(Q$($((gOg(i''$*$9Q;($$(#O#8**##*#9$;((P(#$#9O#((T#R(#=))*#)*8P)*R*)*#*#B))*9P**#<W#F&&%;$V%%0$%$((#O$#%((gO:((P(#%((gP9hP#(i((l''$*'$8(P:(($$(#$#:*#<$8($((Q##(#9Q;((T?%;((P0S00##((h%%PiO(9P00l((|i$(%$jP((##($h#:(O;h#(Q((g;VHg((0(T8P#(g<U(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem broadOK : wideTest 23 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
