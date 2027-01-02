import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B7.result
def raw := trimStage Profile17B7.data 11 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+'P$'8)''$'*//)#))**#';$$Q*'$R$9#8R*P$$#<..&'&9$.&:%O&&%'P$('8*'$8#&&%&%&%$(P$%g(#%%0%(iO$($(Q(l'8)''$8P9O(O$*$$((#))*#**#8'$:#(Q#$(#8$$#(#:P#(Q(#=//)2)8**/):*8))*#)**#@))*9P*8#*#R#<V?&;%%$O%&%P(%;((#&&%(%$(g%;#(P$(%(h%0#(jP<(m'8*''$$(O$$'$8#$8#$$#8**#<'$9(P$$##(#Q(O;(#F%;((P0P#P0#(8h%%(#(i%0#(#i0(gM?&&%$%$jR##$%(#(#9((#<%%(#(Q(|B%%(9Q0#O#:(#E("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B6
