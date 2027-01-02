import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B10.result
def raw := trimStage Profile28B9.data 21 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "38Fjm3*mdG=kCm0LHyx0l~;<Dl8f{6J_:%&HRBFWc>{$a)Qo`}n?u<x16dDe1xKA$~evooT`1u4Kb0!0C;hYQoM(=Ycx^ze3w2vf~^QT{SP<~uy8:mDX2N$Jg}|bSvnS4^2~m!v8xVGKI`SS=11$p+l")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
