import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B10.result
def raw := trimStage Profile17B9.data 13 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$+':$O''$*P$#)8#)**##''$'$'$$Q#$$(##$$($(*#8'$$#$#9$$#<&8'&&%%$P9R%$%$(g''$#$Og&%:((P$(%(h%%(9hP#(i((l''$)$$($Q9P$$(#$(#8**##*#9$$($($S#(#9((#<$U?)8#)*8Q*R*)*#*#B)*9Q**#<VH&&%90$(&%:($#%%((0(hP#$T%0T#(i0(l(U?''$*$8(Q9(##$$(#(#B$$(8Q((#<VH%%0%0$#gO((0(#8((#<V0UnMk$($(Rg8q?(mMC0%O(R("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B9
