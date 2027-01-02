import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 3 WidthRun14B4.result
def mask : Nat := (eval% MaskColumns.widthMask "VBY_`L;oKbU(S<`=PNr9msemS%?59)+JG}hK!aiNhj@GqQL%e?Xir9F=Y4HSszMR!yk}pt<O48W@g9p2mLi+uA}6@IX`=OxJ*umck3Lt1I&iuGlMQzt|h2!v6MwJ&F36MSl:J`;9<u$L}:l(Iz:JI7z6TvSIx|id2ZOLvs4z2kkQ^RGh)w;sEL<F#|MyaSuOHAf03K{:*LVmHr_V%1Z%<1W8cQpYTr<CmdP@tvg~2714Y:2aq3A!ND`o(~?r9")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 3)) (K mask raw 5 4))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B3
