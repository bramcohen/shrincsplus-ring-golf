import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B8.result
def raw := trimStage Profile28B7.data 25 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+7.+8'P8'Q')+'8..)#.)7*++'++'8P)'8$':$7P$'$7*O$9##-7+--&7O&-R&O'&8%++'*'7$$--&>$P%$O%&7%R$&%%$(Q%$((#++')'9P=$*O$7))*#)**##':$7O$#'$7#P8((Q#$((##$$(($#8..)1.)8P)R8#)*811#;..)9**))*#)**##P9R#*#8**#S--&;V7%%O%%$O&$&%%$Q8%7O%$&%%$(&%9(7&&%(%(7#%%(Pi++')'9P9$$''$#'$8*)*#*#8'7$'$8O$#$((##P8P$$(#$#8O##(Q&&%&7%7P%&%;$%%(7%&%#%(7#%:/((P(%jO((/(#R#(j/(h:&-&$&%7$Ok$$%&$#%$h#$$##$#8&&%$%$$j(#$#8j(Q$$#l(o&%%i$hR/((%%(h(#7Oh(jO((%(R##(j/(O:(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 1 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 2 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
