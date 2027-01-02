import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 28)
def raw := trimStage Profile28B9.data 28 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'9P=$*O$7)7#)*7#':$7O$*'$7#P8(R#$#$##$$##(#8&7'&8$P8%&%O%$%7h''$#'$7(&&%&7%%$P(%h((%9h(#O$(%((hO(7j''$*''$7P'R7(#$$((#**##*#8''$8($#$7#$#(#P(8#Q##(#8((O:)7#)*8P*R*)*#*#A))*9O**##*#8ZC&&%&7%%$P%Q9$%%(7%&$#%(7#%:/%(P(%(7#O((/(iP#(j/(m''$*'$8P$R7(#$((#7*#;$'$8((O$##(#8O(S((#D%:/$(T((/%((/(#7%O#(jP(/(Sl//#;y&$(%$$(jP(8h#(#9(#;j$j((#;VG%%(h((U#7((#;V//O(Qh"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
