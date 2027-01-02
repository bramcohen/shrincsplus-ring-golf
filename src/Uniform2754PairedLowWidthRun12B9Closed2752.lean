import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B10.result
def raw := trimStage Profile17B9.data 12 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'$+'9P''$*$8#)7#)**##''$'$$($Q#O#7$$($(#8'$$#$Q$(#;&7'&&%%$O%&Q(&%%$%$((#''$#$Oh&%9((P$(%(i%%(8S#(j(n''$)$$($Q8P$$(#((#7**##*#8$$($((S#(#8((#;$U>)7#)*7P**P##*7#*#A)*8Q**#;*#M#&&%8($#%:((P(8iP#$jP$((S#(j((mV>''$*$$((Q8(##$$(#(#A$$(7Q((#;(#M#%%/%/(R(8P((#;V/U(#Mr(#$o#r>(nMA//T(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 4 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 5 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B9
