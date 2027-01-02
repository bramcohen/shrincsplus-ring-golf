import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B9.result
def raw := trimStage Profile17B9.data 15 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'/++'8P+'9$'8)O$$#)/)#)*8#';$$Q*'$$*P$9#8P#$#9$$#<..&'&9$&;%Q%$%8$(''$#'$8#&&%&%8$(P$%g(#%%gOhP($(Qm'8)''$$(O$'R$8*$$#(#))*#*#9'$:#(#$8#$#9O#(#T#(Q(#=)/)#))*8);R*#**#A))*9P**##*iQ;V?&&%&8%%$Q%9(%8$O((#%&%#%((g%;((P$#%(h%0#(j%%g(Q(m'8*'$8(O$$Q#$8#$(#8**#<$:(R##(#T;((T?%;((P0P#O00##(i%%(Oi%0#(8P0OE(U?&&%(%$j$O((##$%h#9((O;%%(#(Q((l(mH%%(9R#O#:(gD(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
