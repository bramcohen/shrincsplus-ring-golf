import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 7 WidthRun25B8.result
def mask : Nat := (eval% MaskColumns.widthMask "kAvQ|n@~5jD9Y&M:tWrr`PG%;Gt$>&CXW%5Q7KlrE:#^KYZ#eZCo8P;w1L(R?UjAvw)$4&`t3~e:RJ^UmMUAnXB1s_C27LKijQZ9!(>D&}B%`T*D|SWFmn~Aa+Mn?3B;9+cZ1;l0_:!(DL|&{omACjEodkLUhN;EJ`X0gh2)>%ph%K29qERlW++l{CRRQM(YnZOa#_F|X|:brN#)sUnbG`>EU+27$D")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B7
