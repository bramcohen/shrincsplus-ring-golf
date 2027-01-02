import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 21 8 9 WidthRun21B10.result
def mask : Nat := (eval% MaskColumns.widthMask "38Fjm3*mdG=kCm0LHyx0l~;<Dl8f{6J_:%&HRBFWc>{$a)Qo`}n?u<x16dDe1xKA$~evooT`1u4Kb0!0C;hYQoM(=Ycx^ze3w2vf~^QT{SP<~uy8:mDX2N$Jg}|bSvnS4^2~m!v8xVGKI`SS=11$p+l")
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B9
