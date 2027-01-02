import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 5 WidthRun13B6.result
def mask : Nat := (eval% MaskColumns.widthMask "4*jN$uWo:|Aur4t@FvnAY$XX%EhNYqGoTUDga>Y2MG~:D7bNw)|_yX@S<@1IhFi&*+hD%9QnXA75YT;Z(>srT4XyFa~`Q6fE55!hi|Or&2bJ:h%7qpv*eaV~<+2`Q&_tP3<#S=MwPy#A(QPmz7Mp%^t}C4VS4*6gRW_*t|1D_Bb|tbrR`PZehL+7Qc")
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B5
