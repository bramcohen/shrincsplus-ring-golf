import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 15)
def raw := trimStage Profile17B9.data 15 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'8)''$'$P9$8O$*$$($#))*#)**##''$9($Q#$#9$$($(T#$R(#<&&%'&&%%$P&%P(%8$%g(#''$#$((g%;((Pg%((gO(9hP#(i(m''$*$$($O$:P$$(#((#8**#<$$($((R##(#9((O;V?))*#)**R:O**##*#B*8#*Sg;*#M8&&%9($(%;((#O((0(hP#$iP(0(S#(i0(l(U?''$#$$((O$:(##$$##(#B$$(#(Q((#<VH%%($0(S9P((g;V0UnMl#$n#q?(mMC00O(Q(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B10
