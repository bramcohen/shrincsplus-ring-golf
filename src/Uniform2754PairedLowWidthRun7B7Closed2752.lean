import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B8.result
def raw := trimStage Profile17B7.data 7 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'/''$'*+':$$#''$)$$(O)8#)*#8''$'$$S#$#9$$#$#T<(#=&8'&&%%(O%&%&(g&%%$%$#(#''$#$$(g%:iOh(Q(#(jPt''$)$$($Q9#(#$$(#((#8**#<$$($((R#<(#^?)8#)*8P*:##*8#*#B*:Sl*mH&&%9($#%;#(P(9hP#(i%0#(#(SE(v''$*$$(O$:(#Q(#(#B$(T(#MA%%(%((P00#(#:(#=((TM|g9S#(j(l?(|K0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
