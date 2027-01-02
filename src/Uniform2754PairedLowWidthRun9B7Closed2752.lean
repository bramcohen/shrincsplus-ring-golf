import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B8.result
def raw := trimStage Profile17B7.data 9 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'/'+''$P9$O''$)P$#)8#)**##''$'$'($Q*$$#8$$($(#9'$$#$Q$(#<.&&'&&%&$&;%%(O%$%%(g''$#$$(g&%:((Q(%(h%%((#T#(i(#=''$)''$$Q'$$(O$$(*O#8*8#*#9$$($($S#(#9((#<$U?)8#))**Q8*R*#*#B))*8Q**#<VH&&%&%%0$O%:((#%%($0(hO$#$S(%(T#(i0#=((u''$*'$$(Q9(##$$(#$#9**#<$$(8Q((#<(mH%%0%0%R(0((P0(#<00U#=(UMk$(%(k9P(m?((TMs0O(Q0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem broadOK : wideTest 9 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
