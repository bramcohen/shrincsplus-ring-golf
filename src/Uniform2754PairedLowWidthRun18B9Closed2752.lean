import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B10.result
def raw := trimStage Profile28B9.data 18 8 9 source
def mask : Nat := eval% MaskColumns.decMask "++')'9$P;$'8)O$$#)8#)*8#';$$*P*'$$##O$9#R#$#9$$#<.&&'&&%&$&;R%$%%g(''$#'$$(#&&%&%8$(P$%g(#%%(PhO$($(Qh(i''$)''$$Q'Q($8#$$#8*)*#*#9'$:((#$8#$#9O#((T#R(#=)8#))**Q8*:)*#**h?))*9P**##*iQ;V?&&%&8%%$P;(%8$%$((#O$#%((gO:((P(#%(hO#(8S#(i((l''$*'$8(P;#$$(#$(#8**#<$:(R##(#T;((T?%;((P0P#O00##(#9%%(T0#(8P0OE(Uo&$(%$jP((##($l#(O;%%(#(Q((l(mH%%(9R#O#:(gD(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(18+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 18 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
