import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B9.result
def raw := trimStage Profile28B9.data 24 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9P'+')'9$//)#)8**++';$P*P$$''$'8$$#O'$'$$*P$9#8..&'.&9P?'O%%$'8*''$8&;%&%P$&%%gO%9g(P$%g(#%%g%((g'8)''$'$P9R$*$9#))*#)**##''$'8$8P#$8##$;#R#$#R##(Q//)2)9*P;*))*#)*8##2#<)8*)*9O*#*#9P8Q**##V;&;%&%X%;(P(&$%$Q;$P(%$$((%;((#O$(%((gO(8i'+'*'8$$';$Q$#$8(#**##*#9''$$'$8($$(#$#9P($(R##(#Q(O;&&%;$V%%0(%$(gO(#%((gO0%8((Pg%(h%0#((#Sk(p$&g$l$8g(#$((##$$##(#9g$$%((O$$##(#9V((ODh9(8U#0%##(#9(0n(9P((g;O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(24+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 24 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
