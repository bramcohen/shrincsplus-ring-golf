import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 15)
def raw := trimStage Profile17B9.data 15 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'8)''$'$P9$8O$*$$($#))*#)**##''$9($Q#$#9$$($(T#$R(#<&&%'&&%%$P&%P(%8$%g(#''$#$((g%;((Pg%((gO(9hP#(i(m''$*$$($O$:P$$(#((#8**#<$$($((R##(#9((O;V?))*#)**R:O**##*#B*8#*Sg;*#M8&&%9($(%;((#O((0(hP#$iP(0(S#(i0(l(U?''$#$$((O$:(##$$##(#B$$(#(Q((#<VH%%($0(S9P((g;V0UnMl#$n#q?(mMC00O(Q(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
