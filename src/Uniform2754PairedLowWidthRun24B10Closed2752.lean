import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 24)
def raw := trimStage Profile28B9.data 24 8 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P:$''$*O$$#))*#)*7#':$7O$#'$$##'$9#P'$#$#8$$##(Q&7'&&%&$P8%7O%$%7$(''$#'$$(#&&%:(P(%h(#%%/$O(Q$(%((hO(l''$*$8(P:($$(#O((#**##*#8$:((P(#$#8O#((T#R((O:))*#)*7P)*Q7)*#*#A))*8P**#;W#E&&%:$V%%/$O((#O$#%((hO9(7O(#%((hP8iP#(j((m''$*'$7(P9(($$(#$(#8*#;$7($((Q##(#8V((OC%:(7O/R#/%##(j%%(OjP(/(P//m((O:y&$(%$hO%P((##(j#9(O:i#(Q((h:VG%%(h(T7P#(h;U(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
