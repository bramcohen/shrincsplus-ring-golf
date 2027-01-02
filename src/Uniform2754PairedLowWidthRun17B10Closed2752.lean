import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 17)
def raw := stage Profile17B9.data 17 8 10 source
def mask : Nat := eval% MaskColumns.decMask "+'')''$'$';R$*$9#))*#)**##''$'$9Q#O(##$$($$(#Q$#$#Q(#<&8'&&%%$O%&R%8$%$(g''$#$Og&%:((#%%$(%(hO(9hP#(i(m''$*$$($Q9P$$(#((#8**##*#9$$($($S#(#9((#<$U?))*#)**R*R**##*#B)**#*Q**#<VH&&%90%(%;0$P((0(hP#$S0%0S(#(i0(lV?''$*$8(Q9(O$$(#(#B$$(8Q((#<VH%%0%0%#gO(00(#8(0#<((T00TnMk(#%(S9i(l?((TMC0%O(R0"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
