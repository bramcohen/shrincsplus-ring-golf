import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B3.result
def raw := trimStage Profile28B7.data 26 9 2 source
def mask : Nat := eval% MaskColumns.decMask "1#=VH1U?1U?1U3_H3v3v3U+_H+v+v+U/U4|94v/v/U.U3|9.v.v.U+U1|9+v+v+U._H.v.v&|||A.U&_H&v&v&"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B2
