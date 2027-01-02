import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B10.result
def raw := trimStage Profile28B9.data 18 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P:$'7)O$$#)7#)*7#':$$*P*'$$##O$8#R#$#8$$#;-&&'&&%&$&:R%$%%h(''$#'$$(#&&%&%7$(P$%h(#%%(PiO$($(Qi(j''$)''$$Q'Q($7#$$#7*)*#*#8'$9((#$7#$#8O#((T#R(#<)7#))**Q7*9)*#**i>))*8P**##*jQ:V>&&%&7%%$P:(%7$%$((#O$#%((hO9((P(#%(iO#(7S#(j((m''$*'$7(P:#$$(#$(#7**#;$9(R##(#T:((T>%:((P/P#O//##(#8%%(T/#(7P/OD(Up&$(%$kP((##($m#(O:%%(#(Q((m(nG%%(8R#O#9(hC(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
