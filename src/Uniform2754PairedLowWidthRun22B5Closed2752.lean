import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun22B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 22 8 5 WidthRun22B6.result
def mask : Nat := (eval% MaskColumns.widthMask "Lq4XoG(jgBG^i9(KCU:Q}083JB(J^y6u9NP6+z+|s{sNjhn:PgwvuFFHj>1uqNZ%rZ~g~su6bv)3lkj~vvOK?<EMbVC4z#hP}BrbVTfwt4|Dl@Ne{+n_Bxg>)<1>1s%0eLk>zlhKpHF*A:o?ZgT*bo)INHSW?i+KACg+#BwpSDKpe5$mSGw:y+z1S%&I8Th3<Bpc<I|n~kU7#7Dv|^16bK(r?J7G#$AI5=2wKJ$G")
def result := mkRes 22 mask raw
theorem ok : Ok 22 mask raw := ok_of 22 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B5
