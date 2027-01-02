import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B9.result
def raw := trimStage Profile17B9.data 16 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+'9$'8)O$$*)/)#))**#';$8P*'$$*#O$9#8P*$*P$$#<..&'&9$&;%&%O%$P$('8#'$8#&&%&%&%%(P$%g(#%:gO&%$(%(h%%g(i'8)''$8O$'R$O*$$((#))*#*#9''$9((O$$#$#9$$#((T#R((O;//)#))*8);R*#*8#@))*:O**##*iQ;V?&;%%$O%&%Q%8$%%((#&&%#%$(g%;((P$(%((gO(9hP#(i((l'8*'$8(O$$R$8#$(#8**#<'$:P$$##(#T;((T?%;((Y#(8hO(#(iP9Q0l(#mU?&&%$%$kQ##$g#(#9((O;h#(Q((g;nH%%((%(T8P#(g<U(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B8
