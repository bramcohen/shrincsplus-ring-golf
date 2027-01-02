import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B6.result
def raw := trimStage Profile17B7.data 11 8 5 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')''$'$//)#)8*#+':$'$P*P$#''$'$$#8P9Q$8(#9..&+&.&&%P9%O&8'P%('8*'$8(&;%%Q$&%$(#%:gO&O$%(h%%(8i+'')''$'$';$8O$*$$($#))*#**#8''$'$$($Q#P##$$($((#R#(#Q(#<//)2)9*P:**)8#)**##22#<)8*)**Q*#*#9*8U#<*#=&;%%$O%R(&%:($#&&%(%$((O%:S(%((g%%(9hP#(i((l'8)''$8P$'$8(O$#$$(##**##*#9''$9P$$(#(#R#<$(T?&&%9($#%;#(P(9#8P#(i%0(9R#k(#=Vq$g$(Oi$(j#(#9$(#<%%hQ((g;nH%%00%(R(9P((#<X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B5
