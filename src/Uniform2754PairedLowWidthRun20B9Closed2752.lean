import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun20B10.result
def raw := trimStage Profile28B9.data 20 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P?)O$$*)8#)*8#';$8P*'$$*#O$9#8P#$*P$$##(#9..&'&9$&;%&%O%$&%%$(''$#'$8#&&%&8%%$P$%g(#%:$(O&%$(%((g%%(8i''$)''$8P'R9*$$((#*)*#*#9''$9((#$8#$#9O#(8S#(#9((O;)8#))*8P9R*#**#A))*:O**##*iZD&&%&8%%$V%8$%%((#%&%#%$(g%;((P$(%((gO(9hP#(i((l'8*'$8(O$$R$8#$(#8**#<'$:(O$$##(#9V((OD%;((Y#(8hO(#(iP9Rl(#=w&&%(%$k$R$g#(#:(O;jQ((g;VH%%(g(T8P#(g<U(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 20
def result := layer 20 raw offers enormous
theorem broadOK : wideTest 20 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B9
