import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B10.result
def raw := trimStage Profile17B9.data 11 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'$';$8O$*$$($#))*#)**##''$'$$($Q#$*#8$$($(#S#S#=&8'&&%$$O%&%O%(%8$%g(#''$#$Og%:$#(Ph(h%0#(#:%%l(m''$*$$($Q9P$$(#((#8**#<$$($((R##(#9((O;V?)8#)**Q**R*8#*#B)**#*Q**g;*#M8&&%9($#%;((P(9hP#(iP9S#(i(m((u''$*$$((O$:#8$$##(#B$$(#(Q((#<nH%%($0(Q0#(8P((g;W#^Ml#$jP(#q?((TMC00T(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B9
