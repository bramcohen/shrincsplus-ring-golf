import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 27)
def raw := trimStage Profile28B9.data 27 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$''$*O$$*))*#)*8#';$8O$*'$$*#P9((Q#$#(##$$##(#9&8'&&%&$P9O%O%$%8$(''$#'$8(&&%&&%8$P(%g((%:iO$(%(hO(8i''$*'$8(P'8O9(#$$((#**##*#9$;($P(#$#9P9R##(#9((O;)8#)*8Q*Q8)*#*#B))*:O**##*iZD&&%&8%%$P?$O(8O$#%(8#O:0$(P(%((gO((0(hP#(i0(l''$*'$8(P$Q9(#$((#8*#<$;(Q##(#9V((OD%;0((V0%((0(#8%O#(iP(0(Rl0(O;x&$(%$(jS(%##(#:(O;i8P((g;VH%%(g((S0(#8((g;V00O("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
