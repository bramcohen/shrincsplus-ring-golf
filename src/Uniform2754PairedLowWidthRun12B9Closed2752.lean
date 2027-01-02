import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B10.result
def raw := trimStage Profile17B9.data 12 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'$+':P''$*$9#)8#)**##''$'$$($Q#O#8$$($(#9'$$#$Q$(#<&8'&&%%$O%&Q(&%%$%$((#''$#$Og&%:((P$(%(h%%(9S#(i(m''$)$$($Q9P$$(#((#8**##*#9$$($((S#(#9((#<$U?)8#)*8P**P##*8#*#B)*9Q**#<*#M8&&%9($#%;((P(9hP#$iP$((S#(i((lV?''$*$$((Q9(##$$(#(#B$$(8Q((#<(#M8%%0%0(R(9P((#<V0U(#Mr(#$n#q?(mMC00T(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem broadOK : wideTest 12 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B9
