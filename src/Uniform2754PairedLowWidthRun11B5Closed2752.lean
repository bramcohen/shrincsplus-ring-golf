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
def mask : Nat := eval% MaskColumns.decMask "+7.++'7P8R')''$'$..)#)7*#+'9$'$P*P$#''$'$$#7P8Q$7(#8--&+&-&&%P8%O&7'P%('7*'$7(&:%%Q$&%$(#%9hO&O$%(i%%(7j+'')''$'$':$7O$*$$($#))*#**#7''$'$$($Q#P##$$($((#R#(#Q(#;..)1)8*P9**)7#)**##11#;)7*)**Q*#*#8*7U#;*#<&:%%$O%R(&%9($#&&%(%$((O%9S(%((h%%(8iP#(j((m'7)''$7P$'$7(O$#$$(##**##*#8''$8P$$(#(#R#;$(T>&&%8($#%:#(P(8#7P#(j%/(8R#l(#<Vr$h$(Oj$(k#(#8$(#;%%iQ((h:oG%%//%(R(8P((#;X"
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
