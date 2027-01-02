import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 9)
def raw := trimStage Profile17B9.data 9 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'8)''$$#O$'$'(O$8*$$#8))*#*#9$;P'O#$#9$(#<$$T?&&%'%%(g&%:((#%%($0(h$8#$i%%($((S#(i0m(U?$8*$$R($(Q((#<**T$(#(UM@))*#**S8#9**l?**TMC%;#(P0%0(h00l%%O(Q00#(j0(|A$8#$(R(8#9((l?((TMC00#(#iPMMM$%(#(Q0(|MM#(("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
