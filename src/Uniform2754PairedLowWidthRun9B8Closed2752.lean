import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B9.result
def raw := trimStage Profile17B9.data 9 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'$+':$$#''$)$$(O)8#)**##''$'$$#*Q#$*#8$$($#:P#(R#=&8'&&%%(O%&%R%%$%g(#''$#$Og&%9g(#%%$($(h%0#(j%%g;(m''$)$$($Q9((#$$(#((#8**##*#9$$($((R##(#9(#=((T?)8#)*8P**P##*8#*#B)*9Q**g;*mH&&%9($#%;#(P(9hP#(iP9S#(i(mV?''$*$$((O$:#8$$(#(#B$$(#(Q((#<nH%%(%0(Q0#(#Q((#<W#^Ml($jO#(#q?((TMC00T("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B8
