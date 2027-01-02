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
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'++'S)''$$#//)#)**##+':$$Q*'$$##''$9#R#$#9$$#<..&'&9$.&:%%$&&%$&%%g'8*'$$g&&%&%%((Q$%((g%%($((h&O(j%(l+'')''$$#''$'U*$$(##))*#*#9''$9S#$#9$$#(#T#(Q(#=//)2)8**P8*8#))*#)#*g22#<))*9Q*##*i*P;V?&&%&8%%(Q%%0$#&%%$%$(g&&%#%(P%%0%OhO(#%i%0l%%T(m'8*'$8(O$$P##P#$#9**##*Q'$$($Q$$##(R(l(U?&%:((#%%0%0(#8O##(iW0#(#TE(Uo&%$%((P%$(Oq$(O;%%O(Q((l(mH%%((0S##(Q((O;W"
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
