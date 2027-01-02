import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B10.result
def raw := trimStage Profile17B9.data 9 8 9 source
def mask : Nat := eval% MaskColumns.decMask "+'')''$'*':$$#O$*$$#7))*#**P''$8S#$#8$$#(#T;(#<&&%'&&$$(P&%%(h%%$$%h(#''$#$(i%8/jO(l%(mPu''$*$$#(O$9P$$##((#7**O:$$($((R#;(#^>))*#)**R8#7**h*#A**U#M?&%9((#%%/P#Q#(7iO(#(j%/#(kPD(w''$*$$(O$7($(#Q##(#A$(T(#M?%%(8P//#(#B((TM~#(RhS#(m>(~I(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B9
