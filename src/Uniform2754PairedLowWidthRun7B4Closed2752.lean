import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B5.result
def raw := trimStage Profile17B7.data 7 8 4 source
def mask : Nat := eval% MaskColumns.decMask "++'/+'8$P9$$#+'')'$P//)#)**##''$'$$(R*'#Q$($(#9P#$Q$(#<..&'&&%%(&;%gO%$%$((#''$#'$$g&&%8$#Q$(%#9%%#(#Sg(Q0#='8)''$$P$'$$((O$$*$(#8))*#*#9'$($((P$O#$i$(#<V?//)2)*8O)9O##))*#*#92#=))*8Q**#<W#F&&%&%8$Q9((#%%($%(h&%$#%i%%(%((S#(i0#=0(u''$*'$$(Q9(##$$(#$#9**#<$$(8R(#<(mV?%%0%%(R(00Q00#<%%T0(^M:&%$(m8#Qm((uMC%%O(Q00"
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B4
