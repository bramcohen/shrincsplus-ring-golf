import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B8.result
def raw := trimStage Profile17B7.data 11 8 7 source
def mask : Nat := eval% MaskColumns.decMask "++'/++''$P+'9$'8)O$$#)/)#)*8#';$$Q*'$$#O$:#P'$#$#9$$#<..&'&&%&$&;%%P%$%%h''$#'$$(#&&%&%%(gP$%$(g%%($((hP#(i%(l'8)''$$P$'$Q$8*$$#8))*#*#9'$:P$8#$#Q(#(#R$#<(#=//)2))**#);R*#**h?))*9P**##*iQ;*#F&&%&%&%%(P90O%%0$%$#(#O$#%((gO0%0$hO(#(i0(#(j%OE'8*'$8P$:(#$8#$(#8**#<$8($(R#<$g<(#F%;#(P0%00#800#<%%O(Q00#(#:((lMj&$(%$(P%P(h($g(i#(O;%UMs%(9P00"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
