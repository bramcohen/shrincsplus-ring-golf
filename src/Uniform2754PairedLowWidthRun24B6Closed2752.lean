import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 6 WidthRun24B7.result
def mask : Nat := (eval% MaskColumns.widthMask "3n}H387jHrm7(^w$5p1@n7Aff^wk)eZvl|g}9(pBp{5oF|CS@4J8Nu%x(x>mad342z8%e>UXPS!^+{A_D%T1z6)3(|8Uk}HMe<Bk<~Q>cDzvLq;7}jKJKXdNz+;FM{$<IW2@h?%Wdd`5XD~BP*cKlG^0AY&rOVe!L:G~aZH*dYV^2`xm{$iM?aBQx9Qat|nB{QaFRz<(0x87{A@CE{4Q8NMYDw^|?P@#x!JI(!M")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B6
