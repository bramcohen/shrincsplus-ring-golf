import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B10.result
def raw := trimStage Profile17B9.data 10 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'*';$$#O$*$$(O))*#)**##''$'$$#R#$#9$$#$#T<$#=&8'&&%$(O%&%Q%8$%$#(#''$#$((g%:g(Ph(h%0#(j%m(m''$*$$#$O$:#(#$$##((#8**O;$$($((R##(#9(#=V?))*#)**R9#8**g*#B*8#*Sg;*mH&%:($#%;#(P(9hP#(i%0(9Rl(mV?''$*$$(O$:(#Q##(#B$$T(#^H%%(9P00#(#Q(#=((U#M|#jR#i(l?|L0(T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
