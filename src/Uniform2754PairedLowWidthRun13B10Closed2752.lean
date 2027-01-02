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
def mask : Nat := eval% MaskColumns.decMask "'7)''$'*P8$$#O$*$$(O))*#**#7''$8((Q#$#8$$#$(T#R(#<&&%'&&%$(P&%8(%%$$%h(#''$#$((h%9$#hOi(i%/#(#9%w''$*$$((#$:R##((#7**O:$$(8R##(#8((O:V>))*#*7R8#7**h*#A**O*R#M?%:($U(P(8iP#(jP8Rh(j(n((v''$#$$(O$7($(#Q##(#A$$(#(Q(#<VG%%((/(P//#(7P((h:W#^Ml#(jR#r>((TMA//T(("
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
