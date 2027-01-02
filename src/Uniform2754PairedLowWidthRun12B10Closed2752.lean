import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 12)
def raw := trimStage Profile17B9.data 12 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'7)''$$*P8O#O$*$$#7))*#**P''$8S#$#8$$#(#T;(#<&&%'%&%$(P&%%/O%%($%$((#$7#$((h%%/%%h(P(l%/m%(v'$$*$$#(#$:R##((#7**O:$$(8R#;(#^>))*#**S8P**h*#A**TMA%:((P/P#Q(8iP#(j%/(8Rm(nV>''$#$$(O$7($(#Q##(#A$$T(#^G%%(8P//#(#Q(#<((U#M|#(Z#(m>((~H((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
