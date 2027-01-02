import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 7)
def raw := trimStage Profile17B9.data 7 8 10 source
def mask : Nat := eval% MaskColumns.decMask "''$)$'$$#P'$$(O$$(*O#7))*#*#8$$($((S#(#8((#;$U>&&%$%%(h%:#(P(8i$$(#(j%/(8Q%h:(#<V>$$(*($S$((P((#;**T((#(UM>))*#*R*8Q**m>*UMA%%/%/$Q/(/((P//mW(T(~@$$(#$(S7#8((m>(nMA//#(S#MMK$h;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(7+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 7 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 9 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 9 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (fits0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
