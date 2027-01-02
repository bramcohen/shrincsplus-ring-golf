import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B10.result
def raw := trimStage Profile17B9.data 9 8 9 source
def mask : Nat := eval% MaskColumns.decMask "+'')''$'*';$$#O$*$$#8))*#**P''$9S#$#9$$#(#T<(#=&&%'&&$$(P&%%(g%%$$%g(#''$#$(h%90iO(k%(lPt''$*$$#(O$:P$$##((#8**O;$$($((R#<(#^?))*#)**R9#8**g*#B**U#MA&%:((#%%0P#Q#(8hO(#(i%0#(jPE(v''$*$$(O$8($(#Q##(#B$(T(#MA%%(9P00#(#C((TM|g#(RgS#(l?(|K(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem broadOK : wideTest 9 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
