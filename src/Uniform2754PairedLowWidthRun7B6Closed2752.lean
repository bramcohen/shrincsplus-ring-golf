import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B7.result
def raw := trimStage Profile17B7.data 7 8 6 source
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$+':$O''$)P$#)8#)**##''$'$$#$Q*P8$$($#:P#(R#=&8'&&%&$P&%O%(O%$%%((#''$#$$(g&%:#(Q(%(h%0#(j%%g;(m''$)$'($Q'$$P$$(*O#8*8#*#9$$($($S#(#9(#=((T?)82))**Q8*R*#**h?)*9Q**#<*mH&&%&%%($#%;#(P($((hP#$R0(%(R%(k(mV?''$*$$((O$:(##$$(#(#9**#<$$(8Q((#tH%%0%0%Q0(0#(P0(#<V(#M{$($(R(8#9(m?|L00T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B6
