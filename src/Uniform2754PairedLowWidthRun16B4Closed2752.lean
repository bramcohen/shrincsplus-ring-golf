import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B5.result
def raw := trimStage Profile17B7.data 16 8 4 source
def mask : Nat := eval% MaskColumns.decMask "00+.+7''P8'7++')+'7$..)#.))**++'++'7$P)P$O'9$$#++'$'$$##''$7#8-7+--&7O&--&S'&7%$++'*'7$$--&8%%Q$&%%h&&%8$(#P$&jOh%(i++')+'7$P:$''$*'$7#))*#)**##''$''$7(P#P##P8#R#$#(O$$##(#8..)1.)8P)P*Q#)*811##1#8..)7*8))*#)#*hP7#8O##R**O:--&:%S%7&&%%&%%$(P$&$%(Q&&%%$Q$&$%(#&%8(i&&$(O(O%%h(j++')+''$$P9O''$*'$$##))*#*#8''$$'$$(Q#$#(#Q(O8$$##V:&&%&&%7(P9$O%/$%((h&&%#S%8$R(#%#8%%#((T#R/(m--&$i$$OhP(h&$#k$$##$#8&&$$%(i%%##$m#k$$O:(n&&%%h$(S((##%%##/#8Q(k%((/Qj(Q/(O:(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 2 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
