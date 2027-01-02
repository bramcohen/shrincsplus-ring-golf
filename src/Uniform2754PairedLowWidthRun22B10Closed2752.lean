import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 22)
def raw := trimStage Profile28B9.data 22 8 10 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P:$''$*'$7#))*#)**##''$'7$$Q#'$$##$:#7''$#$#8$$#;&7'&&%&$P8%%P%$%%h(''$#$7(#&&%9$(P(%$((#%%($O#Rh((h%(h(j''$*$8Q:($$(#O#7**##*#8$:((P(#$#8O#((T#R(#<))*#)*7P)*R*)*#*#A))*8P**#;VG&&%:$U(%%/(%$((#O$#%((hO9((P(#%((h%/(8i%%h(j((m''$*'$7(P9(#$$(#$#9*#;$7($(R#;$(T(U>%%/%7((W//##(j%%U/(8P//h(j(#nUq$(%(kR##($m>%%(#(Q((h:VGh(8U#9(hC(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(22+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 22 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
