import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B10.result
def raw := trimStage Profile17B9.data 14 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'8$P8$O''$*P$#)7#)**##''$'7$$Q*'$$##$:#7'O#$#8$$#;&7'&&%&$P8%%P%$%%(h''$#$7(#&&%8(hO$(%((h%%($((iP#(j((m''$)$8Q8(O$$(#O#7**##*#8$$($7S#(#Q(#;V>)7#)*7Q*R*)*#*#A))*7Q**#;VG&&%:(S($#%%((/(iO$#%S/%/S(#(j/(mV>''$*$7(Q8(O$$(#$#9*#;$$(7Q((#;VG%%/%7#hO(//(#7//#;(U/UoMk$(%(R(($Q((m>((TMtO(Q//"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(14+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 14 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B9
