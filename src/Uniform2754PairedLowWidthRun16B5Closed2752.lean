import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B6.result
def raw := trimStage Profile17B7.data 16 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+9'+;'Q')'://)2/)8*++'+'+'8P)'9$';$$*+O$'$8#''$9#8.8+..&8O&.R9'&&%&$++'*'8$$.&:%&%&8$P%$O%&%8$(P$&hO%O%$(g++')'9$P;$''$)O$8)8#)*8#';$8O$*'$8#'$:#(O'$($((##$$(8#9//)2/)9P)R9#))*822#</):*8))*#)**##P9#P**#*#9**#<..&;%&;%Q%%P%$O&$&%%$(O%&%&%%$P$%8((%;#(#P(%((gO(8i++')'9$+':$8''$*'$8())*#*#9''$$'$8('$$#$((##$:(#Q(#(#Q(#<&&%&8%%$P;(%;((#P(%((gP9#(P0(%(#8%0#(#:%%#k(o&$&%%$jQh$#%((##$$(#(#9h$%$(Q(#(#i$#S((ODg%9(8U#g(#(#9O#U(9P0(#<("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B5
