import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 13)
def raw := trimStage Profile17B9.data 13 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'8)''$'*P9$$#O$*$$(O))*#**#8''$9((Q#$#9$$#$(T#R(#=&&%'&&%$(P&%9(%%$$%g(#''$#$((g%:$#gOh(h%0#(#:%v''$*$$((#$;R##((#8**O;$$(9R##(#9((O;V?))*#*8R9#8**g*#B**O*R#MA%;($U(P(9hP#(iP9Rg(i(m((u''$#$$(O$8($(#Q##(#B$$(#(Q(#=VH%%((0(P00#(8P((g;W#^Ml#(iR#q?((TMC00T(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B10
