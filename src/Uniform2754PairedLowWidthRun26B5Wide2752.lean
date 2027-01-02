import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B6.result
def raw := trimStage Profile28B7.data 26 9 5 source
def mask : Nat := (eval% MaskColumns.widthMask "3I<5Y;crF|?SRJf{gfFZ&0UnsEWzb;_FO=)ua`YFqMB1+u!0$`{EM1vpP)M{M^NZ70jRN;0)3a=<RQ($r3M7NO3_v|%THC%_Vk3kLX%Z*Rc&qilQX0Y>tEVz#4_01t@:*rZCU`PD6*_QLw*_0<p+O3Tl=Sl?Oy9V52eP*FIRKDmG+wNlA>KQgUN~fHa;fQQ>S)<>)43}BHODdb:%utG4lpe*#2OPVW#`3p+Uz`d+xTzO:BZLFumbvH31z8wZzSLwdUfe_Tiw8y5g(sNUl$|memJ}S79")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
