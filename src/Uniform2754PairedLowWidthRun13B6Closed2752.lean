import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 6 WidthRun13B7.result
def mask : Nat := (eval% MaskColumns.widthMask "1k{U1YY#@:e^HRg0IkB#z2IV<kfb1fp^+VB>Cz8HeUnaMH&1@uHY3_`}L6XB}K7eZYjMtVR+@Sqd1:Z*%mhzo$$Scm%NJ:1FoY:<#>vtb4ubh!y{BN1RO1YUF~l#k(Ts:6hEr+egBQBq_D_0yFrauXuhASFl{U{Z>(d&V>;0")
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B6
