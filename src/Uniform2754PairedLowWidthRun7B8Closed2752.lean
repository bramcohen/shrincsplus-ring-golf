import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B9.result
def raw := trimStage Profile17B9.data 7 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'#';$$P$*$$#8))*#**P''$9S#$#9$$#<V(#=&8'&&$$P%&%%(O%%$$%i''$#$(P%%0%(iO(#(i0(l%U?''$*$$#(O$:P$$##((h**O;$$#(U<(#^?)8#)**Q*9#8**g*#B**U#MA&%:#(#%%0%0O8%0#(#(Q%(#(i00#(j0(|A''$*$$P$8($(R#E$(TMC%0(9P00#(#C((TM|%(#(R(#MMM(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B8
