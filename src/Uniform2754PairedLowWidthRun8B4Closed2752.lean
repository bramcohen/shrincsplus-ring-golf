import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 4 WidthRun8B5.result
def mask : Nat := (eval% MaskColumns.widthMask "2}rpFWkS4SYBet&l*b|Uj$*nP&i6jOe<fJ%DgJ~)Nm(dftjj)}zmrmTX+xr:y{|`z{IQe_h5c2xS&DUE0)F#)F=M=pR`^!Rvx(CV6sX;;xGP?Dm1O!)jACh#M:P_?aWF~LW*KG?uAOgB}m)uUF<KWE;s&QKf!4x_%a1!Soi90IH7mqzJ+0}9HCv~<$%h@iC~Z<tvx#Xi:T}}XN9v1}4lpXEY?")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B4
