import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B7.result
def raw := trimStage Profile28B7.data 24 8 6 source
def mask : Nat := eval% MaskColumns.decMask "00+.+:O=')O'7..)#.)8+:'7O')+'Q';$++R$$''$$'$7#-7+--&-<O&O&'&9++'*'9--&;P'Q%&:%7P%&%%hO%8h(++')++'7P>)O$7)7#)*8':$'$P*'$8O$;T(#$$(O(#7.71.)8P)R).)#)7**11##1#8..)=*#)*8P*U#**#7*7O#8--&;V;%7P$Q$P8%&%P%&%7$O%:Q$P((%%$O(7#++')+'8P>*'$8))*#*7##':$7O$#$7(#P9(($7#$(#7O(#(#8&:%&%O%Q8O8/%(&O(O%(Q>(%$(7O/%/(#(#O(#P7%/#l--&$h&%%P%n(%$$(($$(#$#8l$7h(#$(#7P(R$$##(#8((O:&7%h%7O%O%:(h(7#P#%p(7j(#8//#S(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
