import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B7.result
def raw := trimStage Profile28B7.data 22 8 6 source
def mask : Nat := eval% MaskColumns.decMask "11+/+E')O'8//)#/)9++'+8'8P)+'8$';$O+O$P8''$O$8#.8+..&.&P9&9.&'&:++'*'9$..&<P$P%$&&%&8%Q&%&%%gO%8$((#++')':P>$*O$8)8#)*8#';$'$O$*'$9P9($(P(P##$$(O(#8/82/)9P)R9#)8**22##2#9//):**))*#)*8#P*U#*#9**#S..&<V8%P%8O&$&%8$P9O%O%$&%8$&%:($(&&%$%$((#%%(($(h++')':P>$*'$9))*#**#8';$8O$#$$(##P9((#$$(#$#9O##(Q&;%8O%S<0$(%&%(%$(8%;0%Q(%(8#O((0(#8P#(i0(g;..&$i$&O%&%:&$(%$(8$$(#$#9&&i$(h(#$#9i8P$$#k(m&&%%&%iU%%(g(#8P#(iO00%(R##(i0(O;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B6
