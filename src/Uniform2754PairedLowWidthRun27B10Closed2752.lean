import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 27)
def raw := trimStage Profile28B9.data 27 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P:$''$*O$$*))*#)*7#':$7O$*'$$*#P8((Q#$#(##$$##(#8&7'&&%&$P8O%O%$%7$(''$#'$7(&&%&&%7$P(%h((%9jO$(%(iO(7j''$*'$7(P'7O8(#$$((#**##*#8$:($P(#$#8P8R##(#8((O:)7#)*7Q*Q7)*#*#A))*9O**##*jZC&&%&7%%$P>$O(7O$#%(7#O9/$(P(%((hO((/(iP#(j/(m''$*'$7(P$Q8(#$((#7*#;$:(Q##(#8V((OC%:/((V/%((/(#7%O#(jP(/(Rm/(O:y&$(%$(kS(%##(#9(O:j7P((h:VG%%(h((S/(#7((h:V//O("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B10
