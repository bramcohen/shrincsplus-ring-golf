import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B5.result
def raw := trimStage Profile28B7.data 27 9 4 source
def mask : Nat := eval% MaskColumns.decMask "00+.0+8P+U.+7''33.1.).))00+9''P)+'P++''O7$T$W22-+-8&P:&--&'-&8+0+)+'82-9&7--&'-&S&Q%T%$Q&%&h+7.++'700+8P++')+''$$..)#.))**++''+'7$P*P$Q8$R$'$8''$Q##33.1.7))P9O..)#.))*)441#1#8.7).)8O)#)*)**P9R*)**##))*S22-8&7V--&&-&7%P$P%Q&P7T%%Q7%%$P%&%&$$&&%O$%((00+)0'+''P'O8++'*+O$$).)#)**##00''+''$'++'#'$8P7Q''$$P##R(P--&&-&7%X%%&%8O&$P$$P8%7O%$&%%($&&%9(#P(&(%hO$(%((i2-'h-&&Pi-%O-&$-$%$$++$#'($##j-%&$$O$#&$$#(O%$Qi$#%(R(h#j-&&h&%hU&-%$&%%((&&%#&n&j&&%(&(h#Ph((Q(h#R#O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(27+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 27 raw enormous = true :=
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
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 1 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 1 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 1 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 1 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits5) fits6) fits7) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B4
