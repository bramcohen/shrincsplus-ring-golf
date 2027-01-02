import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 26)
def raw := trimStage Profile28B9.data 26 9 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P:$''$*O$$*))*#)*7#':$7O$*'$$*#P8(#Q#$#8$$##(Q&7'&&%&$P8O%O%$%7$(''$#'$$((&&%&%8$P(%h((%9h(#O$(%((hO(l''$*'$7(P$Q8(#$$((#**##*#8$:((P(#$#8P8R##(#8((O:)7#)*7Q*Q7)*#*#A))*9O**##*jQ:V>&&%&7%%$P:$%7$O((#O$#%(R9/((O$#%((hO(8iP#(j((m''$*'$7(P$R$$(#$((#7*#;$9((Q##(#8V((OC%:/((S(7/%h/(#7%P(jP(/(Rm((O:y&$(%$((O7O(P(%##(#9(O:j7P((h:VG%%(h(T/Q((h;U//"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B10
