import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B5.result
def raw := stage Profile17B7.data 17 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/+8''P:O++')+'8$//)#/))**++'++'8$P)P$O':$$#++'$'$$##''$O*#8.8+..&8O&..&S'&8%$++'*+''$$..&:%Q$&%&g&&%&O%gP$&$%(Pg%((g++')+'8$P;$''$*'$8(//)#)**##+':$$(''$*'$$##P9(R($#P$$##O9//)2/)9P)U#)*)**22##2#9//):**))*#)**gP*U#*#9)*gR..&;%T%%&&%%&%%$(O&$&$%(P%&&%8Q$&$%(Q8$(gP(%(P%%(($i++')+''$$P:O''$*'$$(())*#*#9'8$'$$((O$#$#(##P8(#P$(#$#9$$##(Q&&%&&%8$P%Q(P$%$(##P#%(S9((P(#%i%%#((#9P#S(O;..&$h$$Oj($g$#%(h$$(#$#9h$%((O%%g$#9Qk$l$m&&%%h((S(##O(g#9%%##(k((%Qg##(R(O;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
