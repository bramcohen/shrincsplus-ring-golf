import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 2 WidthRun28B3.result
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDQ@(EOeBpC_hipwN8?:hp%!HYX&5;A=zUwbHq8wLSC8S;S%B&G~?d0&FhnwwxEO^G?hW}8da|nBlFjhn;4PbOq`U=B5@1;zN6^Sli`}i")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
