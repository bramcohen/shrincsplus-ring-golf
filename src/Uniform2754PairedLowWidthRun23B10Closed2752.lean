import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 23)
def raw := trimStage Profile28B9.data 23 8 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P:$''$*O$$#))*#)**##''$'7$7P#'$$##'$9#P'$#$#8$$#;&7'&&%&$P8%7O%$%7$(''$#$7(#&&%:(P(%h(#%%($O(Q$($((hOh(j''$*$8Q:($$(#O#7**##*#8$:((P(#$#8O#((T#R(#<))*#)*7P)*R*)*#*#A))*8P**#;W#E&&%:$V%%/$%$((#O$#%((hO9((P(#%((hP8iP#(j((m''$*'$7(P9(($$(#$#9*#;$7($((Q##(#8Q:((T>%:((P/S//##((i%%PjO(8P//m((~i$(%$kP((##($i#9(O:i#(Q((h:VGh((/(T7P#(h;U(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
