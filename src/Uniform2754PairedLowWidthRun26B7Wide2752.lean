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
def mask : Nat := eval% MaskColumns.decMask "+7.+8'P:P')+'8..)#.)7*++'+7'7P)'8$':$7P$'$7*O$Q##-7+--&7P8P&-&'&8%++'*'7$$--&<O$P%$&&%&7%R$&%%$R%$((#++')'9P=$*O$7))*#)*7#':$7O$#'$7(P8($#P($((##$$(O#8..)1.)8P)R8#)*811#;..)9**))*#)**##P*U#*#8**#S--&;V7%%O%7O&$&%%$$P8%7O%$&%%$$P8/$(P(%$((#%%(O(i++')'9P=$*'$8*)*#*#8'7$'$8O$#$((##P8P$$(#$#8O##(Q&&%&7%7V;/((%&%#%$((#&O8/%(%7(%jO((/(#R#(j//h:&-&$&%7$P%R%&$#%$((#$$(#$#8k$$(i(#$#8j$j$$#l((n&%%lS(h%(h(#7Q(j%&/(%(Q%##(j//O:(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B7
