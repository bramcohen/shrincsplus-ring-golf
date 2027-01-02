import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B8.result
def raw := trimStage Profile28B7.data 18 8 7 source
def mask : Nat := eval% MaskColumns.decMask "+7.++'7P8R')'8$..)#)7**++':$P*O$$*''$''$7#P$P#O$8#8--&+--&7P>'O%%$'7*'$8&:%%Q$&%%$(O%8((#P$%$P%%(($(i'7)''$'$P8R$*$8#))*#*7##''$'$8(P#O(##$$($7#R#$#R#;..)1)8*P9**))*#)*7##1#;)7*)*7P*#*#8P7Q**#;V&:%&%T7O%9$(P(%$$(#P8/%(P(%$((#%%(%/(iP#$j%(m'7*''$7P8R$#$7(#**##*#8''$9(#$$(#$#8P7S#;(n&&%:(&%9/O%%((/(#7P#%S/%/Sh(j/(#;V>i$&%$$hO8$(j#$j$$#;h$($j$$#;(n(#y8((#%%/(%(#7(/##(#Q(n/O(Q(("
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
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 3 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B7
