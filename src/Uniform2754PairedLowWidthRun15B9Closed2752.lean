import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B10.result
def raw := trimStage Profile17B9.data 15 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P9$O''$)P$#)8#)**##';$$P$*'$$#O$:#P'$#$#9$$#<&8'&&%&$P9%%P%$%%(g''$#$8(#&&%9(gP(%$(g%%($((hP#(j(l''$)$'$$Q'$9#$$(#O#8**##*#9$;R(#$#Q(#<$$T?)8#)*8Q*R*)*#*#B))*9P**#<VH&&%&%9(P90O%%($%$#(#O$#%(hO0%%$#(P(#(i00#(j%(l(m''$*'$$(Q9(O$$(#$#:*#<$$(($(Q(#<(UH%%0%8#gQ0(#800#<0%O(R0#(#:(mMk$(%((Q(($i((l?%(TMt(#(Q00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B9
