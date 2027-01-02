import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 28)
def raw := trimStage Profile28B9.data 28 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')':P>$*O$8)8#)*8#';$8O$*'$8#P9(R#$#$##$$##(#9&8'&9$P9%&%O%$%8g''$#'$8(&&%&8%%$P(%g((%:g(#O$(%((gO(8i''$*''$8P'R8(#$$((#**##*#9''$9($#$8#$#(#P(9#Q##(#9((O;)8#)*9P*R*)*#*#B))*:O**##*#9ZD&&%&8%%$P%Q:$%%(8%&$#%(8#%;0%(P(%(8#O((0(hP#(i0(l''$*'$9P$R8(#$((#8*#<$'$9((O$##(#9O(S((#E%;0$(T((0%((0(#8%O#(iP(0(Sk00#<x&$(%$$(iP(9g#(#:(#<i$i((#<VH%%(g((U#8((#<V00O(Qg"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem broadOK : wideTest 28 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
