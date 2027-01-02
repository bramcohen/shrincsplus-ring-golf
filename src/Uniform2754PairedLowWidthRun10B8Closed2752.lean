import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B9.result
def raw := trimStage Profile17B9.data 10 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'/'9$+':$O''$)P$#)8#)**##''$'$$($Q*O#8$$($(#9'$$#$Q$(#<&8'&&%%$P9O(O%$%$((#''$#$Og&%:((P$(%(h%%((#:P#(Q(#=''$)$'($Q9P$$(#($#8**##*#9$$($((S#(#9((#<$U?)8#)*8Q*P##*)*#*#B)*9Q**#<*#M8&&%9($O%R(#%%(9hP#$T$(T#(i(m((u''$*$$((Q9(##$$(#(#B$$(8Q((#<nH%%0%0$R(9P((#<V0#=(UMk$($(m#q?((TMC00T(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B8
