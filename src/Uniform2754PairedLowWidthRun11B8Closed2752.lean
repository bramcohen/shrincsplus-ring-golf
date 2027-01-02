import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B9.result
def raw := trimStage Profile17B9.data 11 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++'.'8$P8$O''$)P$#)7#)**##''$'$'$$Q*$$(##$8(*#7'O#$#8$$#;&7'&&%&$P8%%P%$%%(h''$#$7h&&%8((Q(%(i%%(h(iP#(j((m''$)$'$$Q'$$(O$$(#O#7*7#*#8$$($($S#(#8((#;$U>)7#)*7Q*R*)*#*#A))*7Q**#;VG&&%&%%/$(&%9($#%%($/(iO$#$S(%/T#(j/(m(U>''$*$7(Q8(##$$(#$#8**#;$$(7Q((#;VG%%/%/%#hO(/((#7/(#;(/T/(ToMk$(%(R(8P(n>(nMtO(Q/("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B8
