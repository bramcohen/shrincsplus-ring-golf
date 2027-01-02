import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B10.result
def raw := trimStage Profile28B9.data 21 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P?)O$$*)8#)*8#';$8P*'$8#O$9(*Q*$*#8$$##$#9..&'&9$&;%&%O%$&%%$$''$#'$8(&&%&8%%$P$&g(#%:gO&%$(%((g%%(8i'8)''$8O$'R$O*$$((#*)*#*#9''$9($#$8#$(#8O(9R##(#9((O;)/)#))*8);R*#*8#@))**)**O**##*#9ZD&&%&8%%$V%8$%%((#&&%#%$Q%:($(%8(%((gO(9hP#(i((l'8*'$9O$$Q($8#$((##**#<''$9(O$$##(#9V((OD%;($(T(#O(9#8P#(iP(0(Rl((O;w&&%(%$$(#h$Oh$%##(#9((O;i(Q((g;VH%%(g(T0Q((g<U0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
