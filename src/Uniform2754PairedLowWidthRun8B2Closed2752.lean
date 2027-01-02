import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 2 WidthRun8B3.result
def mask : Nat := (eval% MaskColumns.widthMask "1{n3r^n)v2To:T*Tr8+i7M!SM*>DHQb&@`toL9FFh3=2f!nL4A3{HW8Rx+g2abOCx7ig_D;WPxZ&_(:YA)FW!ardq^8IxqJ`^gd=J7S|;uLM%")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B2
