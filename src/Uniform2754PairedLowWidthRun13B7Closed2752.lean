import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B8.result
def raw := trimStage Profile17B7.data 13 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+'P$'8)''$$*//)#))**#';$$Q*'$$*P$9#8P*$#9$$#<..&'&9$.&:%O&&%'P$('8*'$8#&&%&%8$(P$%g(#%8PhO$($(Qm'8)''$8P9O(O$*$$#(#))*#*#9''$9#(O$$#$(#8$$#(#:P#(Q(#=//)2))*8/):P))*#*8#@))*9P**##*#T;V?&;%%$O%&%9(%8$O((#&&%#%$(g%;#(P$(%(h%0#(j%%g(Q(m'8*'$8(O$$Q#$8#$(#8**#<'$9(P$$##(#T;((T?%;((P0P#Q#(8hO(#(i%0#(#iPE(U?&&%$%$jP((##$g#(#9((O;%%(#(Q((l(mH%%(9U#:(gD("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
