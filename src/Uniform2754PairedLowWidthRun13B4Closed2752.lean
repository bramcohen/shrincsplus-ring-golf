import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 4 WidthRun13B5.result
def mask : Nat := (eval% MaskColumns.widthMask "6?6#gno`ma}z6_Dw+x60~D(F21snr0!jKhzoQscI$Z>J(^GC;:@Z&L4Eoy2XV5zQ(LBp@6_dZoXtWt$K;UyB)YQJlH53}J}?V63m%XdWx#6t3p_KX{}6Pv8jFAeCtPxPNue~zfrLQCn3L7#~xfYjTf5+zu%pk`ots4Uhw}R9=#dw?EQd;x:<6rn8VWP?kI%mZCXy~rKE:O:iC8Volk>VYOmyN$n0:BzPlz9~>uE?)UiXw+3L|Stn0pQ2%MCkJvy}ay%Z~#tEwve}:oSQ^D%$)Wow")
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
