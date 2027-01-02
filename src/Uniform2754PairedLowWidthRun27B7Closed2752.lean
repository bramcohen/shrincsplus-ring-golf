import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B8.result
def raw := trimStage Profile28B7.data 27 9 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P;P')+'9//)#/)8*++'+8'8P)+'8$';$8+O$'$9''$Q*#.8+..&8P9P&.&'&:++'*'8$$..&<P$P%$&;%R$&%%gO%8g(#++')':P>$*O$8))*#)*8#';$8O$#'$8(P9($#P(P##$$(O(#8//)2/)9P)R9#)*922#<//):**))*#)**##P*U#*#9**#S..&<V8%%O%8O&$&%%$$P9%8O%$&%%$$P:$(P(%$$((%%(O((g++')':P>$*'$9*)*#*#9'8$'$9O$#$8##P9(O$$(#$#9O##(Q&;%8O%S<0((%&%#%$$O&O90%(%8(%(8#O((0(#8P#0i%0m.&$i$P%&%P%&$#%$$g$$(#$#9k$(h(#$#9i$i$$##(i((O;&&%%&%iU%%(g(#8Q(k00%((Og##(i00T(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
