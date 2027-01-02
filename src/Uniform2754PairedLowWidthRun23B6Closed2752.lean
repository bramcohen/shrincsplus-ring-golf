import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B7.result
def raw := trimStage Profile28B7.data 23 8 6 source
def mask : Nat := eval% MaskColumns.decMask "11+/+E')O'8//)#/)9+;'8O')+'Q':$'$P$O'$$''$O$8#.8+..&.&P9R&'&:++'*':..&<P'P%%&;%%$P%&%%gO%8h(++')+'9P?)O$8)8#)*9';$'$P*'$9O$;(P(P(#$$(O(#8/82/)9P)R)/)#)8**22##2#9//)>*#)*8#P*U#*#9**#S..&<V<%8P$&%8$P9%&%O%%&%8$Q80%(P$%$$((%%((%(h++')+'9P>$*'$9))*#**#8';$8O$#$8(#P9(O$$(#$#9O##(Q&;%8O%S<0%(%&%(O$((&O90%$%8(%(8#O(00(#R#(i0(g;..&$kO%k&$(%$$(($$(#$#9k$8g(#$(#8P(R$$#k(m&8%k&%O%8$%%(g(#8P#(i%&00%0(8g##(#900O;(("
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
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem part4 : test raw offers 4 2 = true :=
  MaskColumns.slice_of_fits fits4 (by decide)
#print axioms part4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 2 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 2 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem part8 : test raw offers 8 1 = true :=
  MaskColumns.slice_of_fits fits8 (by decide)
#print axioms part8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits2) fits4) fits6) fits8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
