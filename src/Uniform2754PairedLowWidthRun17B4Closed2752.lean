import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B5.result
def raw := stage Profile17B7.data 17 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/+8''P:O++')+'8$//)#/))**++'++'8$P)P$O':$$#++'$'$$##''$O*#8.8+..&8O&..&S'&8%$++'*+''$$..&:%Q$&%&g&&%&O%gP$&$%(Pg%((g++')+'8$P;$''$*'$8(//)#)**##+':$$(''$*'$$##P9(R($#P$$##O9//)2/)9P)U#)*)**22##2#9//):**))*#)**gP*U#*#9)*gR..&;%T%%&&%%&%%$(O&$&$%(P%&&%8Q$&$%(Q8$(gP(%(P%%(($i++')+''$$P:O''$*'$$(())*#*#9'8$'$$((O$#$#(##P8(#P$(#$#9$$##(Q&&%&&%8$P%Q(P$%$(##P#%(S9((P(#%i%%#((#9P#S(O;..&$h$$Oj($g$#%(h$$(#$#9h$%((O%%g$#9Qk$l$m&&%%h((S(##O(g#9%%##(k((%Qg##(R(O;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
