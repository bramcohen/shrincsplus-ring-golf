import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B6.result
def raw := trimStage Profile17B7.data 12 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'+'P8'7O')''$'$..)#)7**++'8$'$P)P$#''$'$$(R$'$$#O$8#8--&+&-&7P:%&7'O%%$'7*''$$(&:%%$P$&%%$(&%9#(#&&%$%$(h%%(7j++')''$'$':$7O$*$$($#))*#)**##''$'$$($Q#P##$$($((#R#$#Q(#;..)1)8*P9**)7#)*7#11#;)9*7P*#*#8)*8Q**#;*#<&:%&$T%P%8($#P$%$$(O%9($Q(%$(h%%($((iP#(j/(m'7)''$7P7$R$#$$(##*7#*#8''$8(O$$(#$#8P7R(#;(#<&&%8/%(%:((#O((/(#7P#%T/(T#(j(#<(n>i$h$$Q7$l#$j$$#;i8P((#;VG%h7(Q%(8P((#;V/U("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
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
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 3 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B5
