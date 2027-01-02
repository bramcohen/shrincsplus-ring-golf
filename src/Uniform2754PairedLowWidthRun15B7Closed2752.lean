import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B8.result
def raw := trimStage Profile17B7.data 15 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7O'+R8)''$'$..)#)7*#+'9$'$'7*'$7#O$8#7V$$(#$#8--&'&8%P:%&&%'O%%$'7*'$7(&:%%P%$&h(#&%8hQ$(%((h%%(7j'7)''$7P8R$*$$($#))*#**#7''$8($Q#$(#7$$($(T#(#8((#;..)1)7**P8*7))*#)**#?))**)**P**#*#8*W#;*#<&:%%$O%S%O8((#&O(%$Q%9P%7(%((hO(8iP#(j((m'7*''$7P$'$7($'$#$$(##**##*#8''$8(O$$(#(#8O#T(O:(#<&&%8($#%:((P(8#7P#(jP8R#l(#<(n>i$%$$(Ti$h#(#8((#;kQ((h:VG%%((%(T7P((#;X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
