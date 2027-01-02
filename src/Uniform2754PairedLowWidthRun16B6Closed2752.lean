import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B7.result
def raw := trimStage Profile17B7.data 16 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9'8O')'9$//)#)9*++';$P)P$$''$'8$$#O'$'$$#P$8*#8..&+..&8P.&='O%&$'8*''$8&;%&Q$&%%gO%9(gP$%$((#%%(($(h++')'9$';$Q$*$9())*#)**##''$'$'$$(P#$8##$$($8#Q$#$#R#<//)2/)8*P;*)8#)*8#22#<);*8O*#**#8P9P**##*iQ;&;%&%X%;(P$&%$$Q;Q$%$((#%%0%0$hO((%(Q(l'+')'8$$';$Q$#$8(#*8#*#9''$:(#$$(#$#9P8S#<(m&&%;$S0%(%%0(%$#gO$#%(hO0%0%#gOg(i0(#<V?h$&g$l$$h(#$(#8$$##(#j$(%(P$$#k$m(#x9((#%%00%0#800##(#9((O;%0O(Q(("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B6
