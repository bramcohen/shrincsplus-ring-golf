import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 11)
def raw := trimStage Profile17B9.data 11 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'U*$$#8))*#*#9'$:S#$#9$$#<V(#=&&%'%&g(P9(g%%($%g(#$8#$(h%%0%0iO(#(i0(#(j%Ot'$$*$$#(#$;R##(#9**O;$$(9R#<(#^?))*#**S9P**gD**TMC%;((P0%0%#O00#(8h%%(#(i%0#(#(S<(mV?$8#$((R(O#8($##(#B$(TMC%0(9P00#(#C((TM|%(#(RgS#(l?(|K((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
