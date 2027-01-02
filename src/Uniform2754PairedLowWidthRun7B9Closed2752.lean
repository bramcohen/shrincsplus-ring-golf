import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B10.result
def raw := trimStage Profile17B9.data 7 8 9 source
def mask : Nat := eval% MaskColumns.decMask "'7)''$$#O$'$'(R*$$#7))*#*#8'$9S#$#8$(#;$$T>&&%'%&(h&%9((#%%($(j$7#$j%%($((S#(j/#<((v'$$*$$P$:R#;**T$(#(UM>))*#**S8P**m>**TMA%:#(P/%/(i//m%%O(Q/(#(kPM>$7#$(R(7#8((m>(hMG%/#(#j/(#MM|%(#(Q~MM("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B9
