import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun22B6.result
def raw := trimStage Profile28B7.data 22 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+:P?/O'8/82/)9+;'8P)+'R'<U$';$8.8+.9&P9&Q&'&:++')+'9..&.&.&8P'&@%&%P%P%$O%O%%g++'/++'8P+R9)''$'$)8#))*8+'<$'8*O$8O$'$:P$'P(Q8((#/82//)8P)R)/)#)8**22##2#9//)?#)*9P8S**P##Q8#8..&.8&8PB%&%P$O&%$P9%&%P%&%9O%;$Q&O$(&%:((#++')+'9P?*O$8))*#)**##';$8O$#'$8(P;O$$($((##$$(P#8&;%&%T8O%;(P(P$Q<P(P((%%0%8#(#O%(%iOg(#9..&'g&%%Pn$%$8($8#$(#8l$$%%$#%((##P(T(#(#9$(#S&8%g%8R%:&0(%(8#%%(#On(8g(#0#9O#((Q00#k(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(22+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 22 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
