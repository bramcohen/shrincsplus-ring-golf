import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B7.result
def raw := trimStage Profile17B7.data 13 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9R')''$'$//)#)8**+':$'$P*P$#''$'$$#R9#8$$(*(#9..&+&.&8P;%&8'O%%$'8*'$8(&;%%$O%$&%h&%9g(Q(%((g%%(8i'8)''$'$P9$8O$*$$($#))*#**#8''$9($Q#P##$$($((#R#(#9((#<//)2)9*P:**))*#)*8##2#<)8*)*8P*#*#9*8U#<*#=&;%&%O%Q%$P9($#P(%$((O%:P%8(%((gO(9hP#(i((l'8)''$8P$'$R$#$$(##**##*#9''$9(O$$(#(#9O#T(OD&&%90%(%;((#O(9#8P#(iP9R#k(#=Vq$g$$(P8$h$g#(#9((#<n((g;VH%%0(%(R(9P((#<X"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
