import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B10.result
def raw := trimStage Profile28B9.data 24 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++'.++'7P+R8)''$7).)#))**#+'9$'$'7*'$7#O$:Q*'O#O$$#$#8--&'&9P=%$O%%$'7#'$7(&:%%$O%$&$%$(P8((#P(%$P%%(($(i'7)''$7P8P$'$*$$($#))*#*#8''$:(P#$((##$$($O#R#$#Q(#;).)#)7**P9P)*#)**#?))**)*7#**##*#8O*U#;*#<&:%7O%S%O$%%/$(&O#%$$(#P:(&%%(%(7#%%($/(iP#$j%(m'7*'$8P$R$'$#$((##**#;''$8((#$$(#$#8Q(S#;(n&&%8/%(%:R((/(#7P#%jO/%/(Rh(j//#;((T>i$%$$((S(7$h#$#8((#;h(($j((#;VG%&/(%((P%(P#7(/#;o//O(Qh"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
