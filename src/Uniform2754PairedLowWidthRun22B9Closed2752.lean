import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B10.result
def raw := trimStage Profile28B9.data 22 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P++'<)''$8)/)#)*8#';$'$P*'$8#O$9(R*O$##$$(#$#9..&'&9$.&<%&&%$O%g''$#'$8(&&%&8%%$P$&h(%:g(#&%$(%((g%%(8i'8)''$8P9P$'$*$$((#*)*#*#9''$9($Q#$((##$$(9#R#(#9((#<)/)#))*8);R*#*8#@))**)**O**##*#9ZD&;%%$O%R:$%%((#&&%#%$S90$(%8(%((gO(9hP#(i0(l'8*'$9O$$R$O#$((##**#<''$9(O$$##(#9V((O;(#=%;0$(S(8O((0(#8P#(iP(0(Rl((O;V?&&%(%$$(#%O$Og#$g#(#9((#<i$i((g;VH%%(g(T0Q((#<V00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B9
