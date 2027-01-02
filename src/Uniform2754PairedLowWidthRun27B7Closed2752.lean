import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 7 WidthRun27B8.result
def mask : Nat := (eval% MaskColumns.widthMask "6}BOR+R)AzX1LeXekH54o|AXTIoDL1l+Sv;=y>L;FdPcWlb2<DX;qM3f^|&:oR4%{xP(EI(&UjsoIP;Ew7op>+ZJmr$HZPoe@rBW0K:MWfjR)+?~2p+XB&Kd~d8>^I(&MPxS~U40tfE6QJ(Mn8vhDFzLq_FuFSwH<%cf_X2<Dy7#:fq^G;dP`q@k5c({^V_I1RAv?=~vQ2#wmGg23tQv93")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B7
