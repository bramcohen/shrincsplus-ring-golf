import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B5.result
def raw := trimStage Profile17B7.data 11 8 4 source
def mask : Nat := eval% MaskColumns.decMask "1++/++'8++'++'8$P)''$$*//)#)*)*#++'9$$Q*'$$##''$9#T#Q$##R..&+.&8%P;$&&%'&%%$(++'*'$$(#&&%&&%%gP$&g(O%9(h&&$(%#(O%%g(i++')''$8+':O(''$*$$((#))*#)#9''$9(R#$#P$$#((#9P#S(O;//)2/))**P:O))*#)**##22#<))**)**R#*#9)*#S*P;*#=.&:%%$&&%O%8(P8$((#P(%($gP9((Q(%((g%%#((iP#R0(l++'*'$9'8$P((O$#$((##**##*#9''$8((O$$##$#9QjQ;(#=&&%90(O%:(##%%((0#9P#%S#((T#R0#=((T?h$&$$hP%(k#$i$$#<g(k$(g;(V#w((%(P%%O0#900#<((T0U("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
