import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 10)
def raw := trimStage Profile17B9.data 10 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'7)''$$#O$'$R$$*$$#7))*#*#8'$9S#$#8$(#;$$T(#<&&%'%&h(&%9(h%%($/j$7#$(P%%/%/S(#(j/n%U>$7*$$#(P($T##(#8**O:$(#(U;(#^>))*#**S8P**hC**TMA%:((P/%/%#O//#((j%%(#R//#(k/(~?$7#$(R((R($#D$(TMA%/(8P//#(#B((TM|%(#(R(#M(~I(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B10
