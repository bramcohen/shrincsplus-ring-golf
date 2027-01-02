import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B8.result
def raw := trimStage Profile28B7.data 26 9 7 source
def mask : Nat := eval% MaskColumns.decMask "+8/+9'P;P')+'9//)#/)8*++'+8'8P)'9$';$8P$'$8*O$Q##.8+..&8P9P&.&'&9%++'*'8$$..&=O$P%$&&%&8%R$&%%$R%$((#++')':P>$*O$8))*#)*8#';$8O$#'$8(P9($#P($((##$$(O#9//)2/)9P)R9#)*922#<//):**))*#)**##P*U#*#9**#S..&<V8%%O%8O&$&%%$$P9%8O%$&%%$$P90$(P(%$((#%%(O(h++')':P>$*'$9*)*#*#9'8$'$9O$#$((##P9P$$(#$#9O##(Q&&%&8%8V<0((%&%#%$((#&O90%(%8(%iO((0(#R#(i00g;&.&$&%8$P%R%&$#%$((#$$(#$#9j$$(h(#$#9i$i$$#k((m&%%kS(g%(g(#8Q(i%&0(%(Q%##(i00O;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
