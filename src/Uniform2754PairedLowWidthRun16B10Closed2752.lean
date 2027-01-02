import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 16)
def raw := trimStage Profile17B9.data 16 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'8)''$'$P9$8O$*$$($#))*#)**##''$'$$($Q#O#8$$($(#S#$R(#<&8'&&%%$O%&%P(%8$%g(#''$#$Og%;((P$(%((gO(9hP#(i(m''$*$$($Q9P$$(#((#8**#<$$($((R##(#9((O;V?))*#)**R:O**##*#B*8#*Sg;*#M8&&%90$(%;((#O((0(hP#$T%0T#(i0(l(U?''$*$$((Q9(##$$(#(#B$$(8Q((#<VH%%0%0(#gO((P8((#<V0UnMk(#$gR9q?(mMC0%O(R("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B10
