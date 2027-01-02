import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B5.result
def raw := trimStage Profile17B7.data 9 8 4 source
def mask : Nat := eval% MaskColumns.decMask "+7.++''$O'++'S)''$$#..)#)**##+'9$$Q*'$$##''$8#R#$#8$$#;--&'&8$-&9%%$&&%$&%%h'7*'$$h&&%&%%((Q$%((h%%($((i&O(k%(m+'')''$$#''$'U*$$(##))*#*#8''$8S#$#8$$#(#T#(Q(#<..)1)7**P7*7#))*#)#*h11#;))*8Q*##*j*P:V>&&%&7%%(Q%%/$#&%%$%$(h&&%#%(P%%/%OiO(#%j%/m%%T(n'7*'$7(O$$P##P#$#8**##*Q'$$($Q$$##(R(m(U>&%9((#%%/%/(#7O##(jW/#(#TD(Up&%$%((P%$(Or$(O:%%O(Q((m(nG%%((/S##(Q((O:W"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 7 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 7 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
