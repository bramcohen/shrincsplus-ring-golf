import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B6.result
def raw := trimStage Profile28B7.data 19 8 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/+:1+<'++'/O'8/82/)9+;'8O')+'Q':$'$++Q'$$':$8#.8+..&.&P9&8O&'&:++')'9$..&<P'P%$&;%R%&%%gO%8i++')':P?)O$8)8#)*8#';$'$P*'$9O$9($#S$(#$:(#8/82/)9P)R)/)#)8**22##2#9//):**))*#)*8#P*U#**#8*8O#9..&<V<%8P$&%8$P9O%P%&%8$&%:($(&&%$%$$(#%%$O(h++')':P?*'$9))*#**#8';$8O$#$8(#P9(##$8#$#9O(#(Q&;%8O%S<($(&&%(P(#%;0%(P(%(8#O(00(#8P#(i%(#<..&$i$g&%&%P%&%(%$((#$$(#$#9&&i(8g(#$#9P9P$$#k(m&&%%&%8(S(8%%(g(#8P#(iO00%(R##(i0(O;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(19+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 19 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
