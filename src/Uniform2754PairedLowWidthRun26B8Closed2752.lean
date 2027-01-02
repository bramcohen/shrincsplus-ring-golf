import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B9.result
def raw := trimStage Profile28B9.data 26 9 8 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7P8R')'8$..)#)7**++';P*P$$':$$*P$'$7#O$8#7--&+--&7P&-&;'&&%&$'7*'7$$&<%P$&%%hO%9R$&h((&%h%$((#'+')'8$'<P$*'$7())*#)**##''$'7$7P#$7(#$:(R#$(#7O##(#8..)1)8*P=*#)*8#1#;):*7O*#*#8P8P**##*#T:&<%S%Q%%&%7$P(P$(P&7%7P$%7((%:((#P(%((hO(8i'+'*'7$$':$Q$#'$$((**##*#8''$$'$;#$(#7P(T##(#T:&&%%&%7$Q</(O((#O$#%((hO9(7O(#%((hO#(7iPl((p$i$kRh$#%((##$$##(#8i$%$h#$%##(#8h(S((h:(#p%h(7Q7P/%##(#8(Uh((/(P((h:W"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B8
