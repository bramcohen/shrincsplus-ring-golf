import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B7.result
def raw := trimStage Profile28B7.data 18 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9R')'://)#/)8*++'+':P)P$$';$$*P$'$8#O$9#8.8+..&8O&.R9'&&%&%'+'*'8$$&;%&%P$PgO%&%%g(P$%g(#%%g%(h++')':P;$''$*O$8))*#)**##''$'8$8P#'$$(#$;#O'O#$(#8$$##(#9//)2/)9P)R9#)*922#<);*8O*#*8##P9#8*8#*#Rg;..&B%&%O%;$P$&O$(P&%&%%$P$%8((%;#(#P(%((gO(8i++')'9$'<$P$*'$8(*)*#*#9''$$'$8($8#$(#8P(T##(#Q(O;&&%&8%8P;$%%0$O((#O%#%((gP9((P(#%i00#(#:%Ok(#n&$&%%$$iRg$#%((##$$##(#9h$%$i$##(#9V((ODg%9(8U#0%##(#9Vg(9P((g;("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B6
