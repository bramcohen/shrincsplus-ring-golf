import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 17)
def raw := stage Profile17B9.data 17 8 10 source
def mask : Nat := eval% MaskColumns.decMask "+'')''$'$':R$*$8#))*#)**##''$'$8Q#O(##$$($$(#Q$#$#Q(#;&7'&&%%$O%&R%7$%$(h''$#$Oh&%9((#%%$(%(iO(8iP#(j(n''$*$$($Q8P$$(#((#7**##*#8$$($($S#(#8((#;$U>))*#)**R*R**##*#A)**#*Q**#;VG&&%8/%(%:/$P((/(iP#$S/%/S(#(j/(mV>''$*$7(Q8(O$$(#(#A$$(7Q((#;VG%%/%/%#hO(//(#7(/#;((T//ToMk(#%(S8j(m>((TMA/%O(R/"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B10
