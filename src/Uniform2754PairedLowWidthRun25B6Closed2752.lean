import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 6 WidthRun25B7.result
def mask : Nat := (eval% MaskColumns.widthMask "3n_cQDUbH&+vLlmUkqiaHiHUaoMy+}bgt3{(Av?!|7Y4}mHU!qIZ6#kQdrA5IK3;%s6CBBu0K)No7=GD*z?)9{)m^V14YKOazbD<eg4jjbw~Mp!ONC=(B4ul>s&h_C#sIFT*{E?n2b`P=k:Pfl}YlaVJl9LM4w3#T(_fW{_t63XlbHfrUnhD+$koL*?JyaW+JJ&@Y>^IJjpr%zoIWtlYNq7W`swSu?>2p+3ttv9")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B6
