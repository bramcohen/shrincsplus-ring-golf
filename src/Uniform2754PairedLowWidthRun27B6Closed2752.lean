import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B7.result
def raw := trimStage Profile28B7.data 27 9 6 source
def mask : Nat := eval% MaskColumns.decMask "00+.+9P=')O'7.7#.)8+:'+'O')+'8P;T$$':$7-7+-D&'&9++'*+'8--&-7&7P'&?%R%P%$O%O%%h++')++'7P+R8)''$'$)7#))*7'+'>*'$8O$'7S$'$7('$9((#.71..)7P)R).)#)911##1#8..)>#)*8P*T*#*7##P7#8--&-7&7P&-&>%R$O&%%P>%&%8O%;T$$%:(7++')+'8P'R8*''$7))*#)**##';$'7$#'$8P>#$((##O((O#7&:%&<R%;P(P$$P;P(P((%%/%7(Q((%jQ(#8--&'-&8P&P%j(&%$9(#$((##j&i$%%$#%((##P$%$l#(#8$$#S&;%&;%O%i%%(7%%h%n7((i(i#j(8P//#l(("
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
theorem fits5 : MaskColumns.fitsSlice mask raw 5 2 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 2 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem part7 : test raw offers 7 2 = true :=
  MaskColumns.slice_of_fits fits7 (by decide)
#print axioms part7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits5) fits7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B6
