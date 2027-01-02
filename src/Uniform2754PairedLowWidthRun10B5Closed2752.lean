import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B6.result
def raw := trimStage Profile17B7.data 10 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8O'+Q$P)''$O//)#))**#+':$$Q*'$P''$'$$#8P9P$$(#;..&+&9$.&:%O&&%'P$('8*'$8#&&%&%&%$(P$%g(#%90i&%$(%(P%$#(j'8)''$8P9O(O$*$$($#))*#**#8''$9#(Q#$(#8$$($#:P#(Q(#=//)2)8**P9*8))*#)**##22#<))*:P**#*#9**#<V?&;%%$O%&%P(%;((#&&%(%$(g%;#(Q(%(h%0#(j%%(k(m'8)''$$(P$'$8#$'$#$$#8**#<'$9(P$$(#(#Q(#<(U?&%:((#%%0P#Q(9hP#(i%0#(#iPE(Uo&%$%$jR#i#(#9((#<%%(8Q((l(mH%%((0(Q0O(#9((#<(#U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
