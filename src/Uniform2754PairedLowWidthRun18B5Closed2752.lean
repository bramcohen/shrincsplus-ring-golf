import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B6.result
def raw := trimStage Profile28B7.data 18 8 5 source
def mask : Nat := eval% MaskColumns.decMask "00+.+8'+:'Q')P7.71.)8++'+7'7P)+'7$':$O++R7''$$'$7#-7+--&7P8R&'&8%++'*'8$--&;P'P%$&&%&7%Q&%&%%$(O%7$((#++')'9P>)O$7)7#)*7#':$7P*'$7(O$8($#T##$$(($(#7.71.)8P)R).)#))*711##1#8..)9**))*#)*7#P9#Q#*#8**#S--&;V7%P%%$O&$&%%$Q8%7O%%&%%$(&%9(P&%$%$((#%%(($(i++')'9P:$''$*'$8))*#**#7'9$8O$#$$(##'$9P$$(#$#8O##(Q&:%7O%&%Q;((#&&%(%$P%:O(P(%(iO(8#R#(j/(h:--&$j$h&%&%P%&$(%$i$$(#$#8&&i$h#h(#$#8kQ$(#;(U&&%%&%%$(Q7(7%%((/(#7P#(jP(/(Q/##(j((O:O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B5
