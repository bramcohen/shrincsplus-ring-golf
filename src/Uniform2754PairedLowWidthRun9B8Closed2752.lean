import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B9.result
def raw := trimStage Profile17B9.data 9 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'$+'9$$#''$)$$(O)7#)**##''$'$$#*Q#$*#7$$($#9P#(R#<&7'&&%%(O%&%R%%$%h(#''$#$Oh&%8h(#%%$($(i%/#(k%%h:(n''$)$$($Q8((#$$(#((#7**##*#8$$($((R##(#8(#<((T>)7#)*7P**P##*7#*#A)*8Q**h:*nG&&%8($#%:#(P(8iP#(jP8S#(j(nV>''$*$$((O$9#7$$(#(#A$$(#(Q((#;oG%%(%/(Q/#(#Q((#;W#^Ml($kO#(#r>((TMA//T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B8
