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
def mask : Nat := eval% MaskColumns.decMask "+7.++'+'P8R')'8$..)#.)7*++'+'9P)P$$':$$#P$'$$*P$8#7--&+--&7P-&Q8'&&%&$'+'*'7$$&:%&%P$&%%hO%8($(P$%h(#%%i(i++')'8$+'9$O''$*P$())*#)**##''$'7$7P#$7(#$:#7P#$(R#;..)1.)8P>#)*811#;):*7O*#**#7P8P**##*#T:-&;%&:%Q%:(P$&O$Q&%8$P$O$(#%%/%%$#Q$(%(iOh(j++')'7$$':$Q$*'$7#*7#*#8''$:($7#$(#7O((T##(#8((O:&&%&%&%%$P8/%(%%/$O#(#O%#%((hO/%7#(P(#/j//#(#9/(h:(#p$&%%$m$$i$#%((##$$##(#8h$$%((O$$##(#8$(O:(U>i8(7U#/%##(#8(/o#(R(("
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
