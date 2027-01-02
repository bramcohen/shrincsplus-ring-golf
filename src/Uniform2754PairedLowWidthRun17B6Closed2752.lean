import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B7.result
def raw := stage Profile17B7.data 17 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9R')'9$//)#/)8*++'+':P)P$$';$$#P$'$$*P$9#8..&+..&8P.&Q9'&&%&$'+'*'8$$&;%&%P$&%%gO%9($(P$%g(#%%h(h++')'9$+':$O''$*P$())*#)**##''$'8$8P#$8(#$;#8P#$(R#<//)2/)9P?#)*922#<);*8O*#**#8P9P**##*#T;.&<%&;%Q%;(P$&O$Q&%9$P$O$(#%%0%%$#Q$(%(hOg(i++')'8$$';$Q$*'$8#*8#*#9''$;($8#$(#8O((T##(#9((O;&&%&%&%%$P90%(%%0$O#(#O%#%((gO0%8#(P(#0i00#(#:0(g;(#o$&%%$l$$h$#%((##$$##(#9g$$%((O$$##(#9$(O;(U?h9(8U#0%##(#9(0n#(R(("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
