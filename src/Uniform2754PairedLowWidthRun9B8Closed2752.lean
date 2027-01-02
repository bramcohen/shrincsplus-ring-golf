import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 9 8 8 WidthRun9B9.result
def mask : Nat := (eval% MaskColumns.widthMask "7&HaG%%<(41ulob}te^sV~>B_qR)}B*jOZ+*_{_%8=6l*s{)JiI:k{l&e2waWO=_Do%@PdMb73_MP8}^<dp6=dlv7BMC$r8eh6=37U46X<iTvvdd|A+@3m`(1!D{i`IJmMl%!&cmVR=QrDRkmKQ^gNnMMbi")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B8
