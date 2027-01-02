import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B8.result
def raw := trimStage Profile17B7.data 9 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'.'+''$P8$O''$)P$#)7#)**##''$'$'($Q*$$#7$$($(#8'$$#$Q$(#;-&&'&&%&$&:%%(O%$%%(h''$#$$(h&%9((Q(%(i%%((#T#(j(#<''$)''$$Q'$$(O$$(*O#7*7#*#8$$($($S#(#8((#;$U>)7#))**Q7*R*#*#A))*7Q**#;VG&&%&%%/$O%9((#%%($/(iO$#$S(%(T#(j/#<((v''$*'$$(Q8(##$$(#$#8**#;$$(7Q((#;(nG%%/%/%R(/((P/(#;//U#<(UMk$(%(l8P(n>((TMs/O(Q/("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B7
