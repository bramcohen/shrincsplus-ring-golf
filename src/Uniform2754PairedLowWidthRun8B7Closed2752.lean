import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B8.result
def raw := trimStage Profile17B7.data 8 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'.'8$+'9$'*''$)O($#)7#)**##''$'$$#$Q*P7$$($#9P#(R#<&7'&&%%$O%&%P(P$%%((#''$#$$(h&%8h(P$(%(i%/#(k%%h:(n''$)$'($Q8P$$(#($#7*7#*#8$$($((S#(#8(#<((T>)7#)*7Q*P#P*#*#A)*8Q**#;*nG&&%&%%($#%:#(P(8iP#$jP8S#(j(nV>''$*$$((O$9#7$$(#(#A$$iQ((#;oG%%/%/(Q/#(#Q((#;W#^Mk$($k%(7#r>oMA//T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B7
