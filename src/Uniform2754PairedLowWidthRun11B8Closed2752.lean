import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B9.result
def raw := trimStage Profile17B9.data 11 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "1HTR~eNxth5>Q7KBFwAD&6rN~QF$Z4z?br<1iES4>gYg)aIL1Jbdq0Rcfz+yHYyv=%;(J2Vy=9`MDdUGv)WRl>g>d`u>u4FYhL5&``*JZ*RofYfJu766$yBtm2R#Bx`d$G#$Geawq4z<!QO4s<p")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B8
