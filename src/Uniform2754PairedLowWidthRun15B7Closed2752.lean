import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 15 8 7 WidthRun15B8.result
def mask : Nat := (eval% MaskColumns.widthMask "31r^?S~5er+;B)_61M!e7sFCo%WN*y{Kl%*Hb90y3G)*7Jmpwe;P#dG|5QYLzaJWPbJDw=;JY6BTsQ%j>jRK6d!#n%6T)OSW2Bt8a=NK(Twv^R=Z^sNQf_0Q:)>5R3mQw$6@whZHz48Dry{:>`*AYY;")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B7
