import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 5 WidthRun23B6.result
def mask : Nat := (eval% MaskColumns.widthMask "g2K4TJZi|C?rCg`^KKFW?4:26Rlzee{sGezt#8Q_@Y=ELM33hJct@:cx+ufSMUkL%B~=qN@h);#DfWM0yF_q0B<C:~R%AG|JWPrx$fy#?)sETmIw=Bl:HBJtdymDT2:{=q`;`#d$j8OdQ<pO{B;fOy9(!25z*8:w57)k#XszZKMGCH$6!Gj5!WHzuM`FjuGaQ!!{4N*<an5rwd3%Z)tMNCD")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
