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
def mask : Nat := eval% MaskColumns.decMask "'8)''$$*P9O#O$*$$#8))*#**P''$9S#$#9$$#(#T<(#=&&%'%&%$(P&%%0O%%($%$((#$8#$((g%%0%%g(P(k%0l%(u'$$*$$#(#$;R##((#8**O;$$(9R#<(#^?))*#**S9P**g*#B**TMC%;((P0P#Q(9hP#(i%0(9Rl(mV?''$#$$(O$8($(#Q##(#B$$T(#^H%%(9P00#(#Q(#=((U#M|#(Z#(l?((|J((U"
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
