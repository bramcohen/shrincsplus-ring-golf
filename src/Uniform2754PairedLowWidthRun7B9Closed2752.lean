import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B10.result
def raw := trimStage Profile17B9.data 7 8 9 source
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'$'(R*$$#8))*#*#9'$:S#$#9$(#<$$T?&&%'%&(g&%:((#%%($(i$8#$i%%($((S#(i0#=((u'$$*$$P$;R#<**T$(#(UM@))*#**S9P**l?**TMC%;#(P0%0(h00l%%O(Q0(#(jPM@$8#$(R(8#9((l?(gMI%0#(#i0(#MMM%%(#(Q|MM9("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
