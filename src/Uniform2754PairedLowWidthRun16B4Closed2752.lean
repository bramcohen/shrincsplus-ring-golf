import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B5.result
def raw := trimStage Profile17B7.data 16 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/+8''P9'8++')+'8$//)#/))**++'++'8$P)P$O':$$#++'$'$$##''$8#9.8+..&8O&..&S'&8%$++'*'8$$..&9%%Q$&%%g&&%9$(#P$&iOg%(h++')+'8$P;$''$*'$8#))*#)**##''$''$8(P#P##P9#R#$#(O$$##(#9//)2/)9P)P*Q#)*922##2#9//)8*9))*#)#*gP8#9O##R**O;..&;%S%8&&%%&%%$(P$&$%(Q&&%%$Q$&$%(#&%9(h&&$(O(O%%g(i++')+''$$P:O''$*'$$##))*#*#9''$$'$$(Q#$#(#Q(O9$$##V;&&%&&%8(P:$O%0$%((g&&%#S%9$R(#%#9%%#((T#R0(l..&$h$$OgP(g&$#j$$##$#9&&$$%(h%%##$l#j$$O;(m&&%%g$(S((##%%##0#9Q(j%((0Qi(Q0(O;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
theorem fits3 : MaskColumns.fitsSlice mask raw 3 2 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 2 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
