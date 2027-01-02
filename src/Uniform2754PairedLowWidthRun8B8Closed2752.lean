import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B9.result
def raw := trimStage Profile17B9.data 8 8 8 source
def mask : Nat := eval% MaskColumns.decMask "++')''$'*';$$#O$*$$#*#)8#)*#8''$'$$S#$#9$$#$#T<(#=&8'&&%$(O%&%&(g%8$%g(#''$#$((g%:iOl%(#(jPt''$)$$($O$:#(#$$##((#8**O;$$($((R#<(#^?)8#)**Q*9#8*8#*#B*8#*Sl*mH&%:($#%;#(P(9hP#(i%0#(#(SE(v''$*$$(O$:(#Q##(#B$$T(#MA%%(9P00#(#:(#=((TM|g#jRj(l?(|K0("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
