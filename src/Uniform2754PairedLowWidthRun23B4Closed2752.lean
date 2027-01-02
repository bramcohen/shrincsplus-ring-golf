import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B5.result
def raw := trimStage Profile28B7.data 23 8 4 source
def mask : Nat := eval% MaskColumns.decMask "00+.0+8P+Q'+7.+'833.1.)800+8'7+7)+'R'9$$Q+U'$$*#22-+-7&&P9O--&'-&8++')+'8--&--&8P'P%%P8%%$P%&%&h&&%O$%((++'.+'8P+U)'7$$..)#)*)**++'9$$P*'$P''$'O7#P$P#R$((O33.1.).))P7Q..)#O)**44##1#8..)).))**P#)**#Q*Q#))*#)#T*#8--&--&8Y9%%P$&%&$$P9%%P%&%&$$&&%&O%$(P$&$%(R%($h00+)+'8O''R++'*'$'$$))*#)**##++'9$$''$#'$$#(P$Q#P#'(S($#8--&9%%S%7&&%%&%%$(P(&$%((-O%&%7(&O$&$%(Q7((hO$(R%%(Om'-nT%(&$%((''$#$#(##--&j($h$#%((##P$T(#$#8h#Si9%$T$$&&i((##Oh%jO%i$(P(h#k((O8O#p("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(23+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 23 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B4
