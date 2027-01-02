import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B6.result
def raw := trimStage Profile17B7.data 14 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#/)8*++'+'9$P)P$$';$$#P$'$$*P$9#8.8+..&8O&.&='O%&$++'*''$8&;%%Q$&%%gO%9(gP$%$((#%%h(h++')'9$+':$O''$*P$#))*#)**##''$'$'$$(P*$8(#$;#8'O#$(P$$#<//)2/)8*P;*)8#)*8#22#<);**P*#**#8P9P**##*#T;.&:%&%&S8O%;(P$&O$Q&%%0%Q$O((#%%0%0$hO$(%(Q0l++')'8$$';$Q$*$8(#*8#*#9''$:(#$8#$(#8O(8#R##R((l&&%&%9(&%:0O%%0$0$#gO%#%(hO0%0%R(#(#90(#<V?h$&%$$gO9$(h$#$(#8$$##(#j$(%(Q$#k$m(#x9((#%%00%(#800##(#T;V(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem broadOK : wideTest 14 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 3 := by decide +kernel
theorem part3 : test raw offers 3 3 = true := P f3
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B5
