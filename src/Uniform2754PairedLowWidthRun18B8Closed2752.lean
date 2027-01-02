import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B9.result
def raw := trimStage Profile28B9.data 18 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7O'+R8)''$7..)#))**#+'9$'$'7*'$7#O$8(*Q*O#7$$(#$#8--&'&8%P:%&&%'O%h'7*'$7(&:%%$O%$&i(&%8h(#O$(%((h%%(7j'7)''$7P8P$'$*$$((#))*#*#8''$8($Q#$(#7$$($(T#(#8((#;..)#)7**P8*7))*#)**#?))**)**O*7#*#8X#;*#<&:%%$O%S%7$%%($#&&%#%$((O%9($#%7(%((hO(8iP#(j((m'7*'$8P$R$'$#$$(##**#;''$8(O$$##(#8W(O:(#<&&%8($(%:((#O(8#7P#(jP(/(Rm((O:V>i$%$$(Ti$h#(#8((#;j7P((h:VG%%((%(T/Q((#;V/("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
