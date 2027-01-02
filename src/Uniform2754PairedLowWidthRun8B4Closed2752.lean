import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B5.result
def raw := trimStage Profile17B7.data 8 8 4 source
def mask : Nat := eval% MaskColumns.decMask "+8/++''$O'+'9O'')O$$#//)#)**##+':$$#''$*'$$#O$9#9''$#R$$#<..&'&&%%$.&:O(&&%$%$$(#''$#'Og&&%9((Q$%((g%%($(iP#S(l+'')''$$#''$''$S*$$#8))*#*#9'$:R(#$#9$(#<$$T(#=//)2))*8/)9*8#))*#)#*g22#<))*8Q**##V;V?&&%&&%%$Q90(#%%0$%(#8&&$#%i%%0%0(R(#(i0(l%U?'8*'$$(P$:#O$$#$#9**#<$$(($S#<$m(#F&%9$P%%(%0(Q0#<%%O(Q00O;0(TMj&%(%((jO#i%g(Q((O;%U(#MA%%(8R0#<(#U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
