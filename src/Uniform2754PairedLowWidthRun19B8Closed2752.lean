import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B9.result
def raw := trimStage Profile28B9.data 19 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7O'+R8)''$'$..)#)7*#+'9$'$'7*'$7#O$'$$(R9#O$$*$#8--&'&9P:%&&%'O%%$'7*'$7(&:%%$O%$&i(&%8h(#&&%(%((h%%(7j'7)''$7P8R$*$$($#))*#*#8''$8($Q#$((##$$($((#R#(#Q(#;..)1)7**P9O))*#)**#?))**)*7O**#*#8*W#;*#<&:%%$U7&%8($(&O#%$$(#P8($(&%%(%((h%%($((iP#(j%(m'7*''$7P$'$9'$#$$(##**##*#8''$8(O$$(#$#8Q(R(#;(#<&&%8/%(%:(7O((/(#7P#$jP//(S#(j/(#;(U>i$%$$((Sh#$h#$#8((#;i($j((#;VG%&((%(Q%O/Q((#;V//T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
