import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 11)
def raw := trimStage Profile17B9.data 11 8 10 source
def mask : Nat := eval% MaskColumns.decMask "'7)''$$#O$'U*$$#7))*#*#8'$9S#$#8$$#;V(#<&&%'%&h(P8(h%%($%h(#$7#$(i%%/%/jO(#(j/(#(k%Ou'$$*$$#(#$:R##(#8**O:$$(8R#;(#^>))*#**S8P**hC**TMA%:((P/%/%#O//#(7i%%(#(j%/#(#(S;(nV>$7#$((R(O#7($##(#A$(TMA%/(8P//#(#B((TM|%(#(RhS#(m>(~I((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B10
