import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 8 8 8 WidthRun8B9.result
def mask : Nat := (eval% MaskColumns.widthMask "TxE*9)UGWc:0yHH$SweghKRXKrgazMc%U;OtnordU!|wU{`J*P@9RETq<?w*J%Z86S|EZM`;KMv:7P;H!ZLR4#=Pl:d20Q~$JGN!CA1@a2w;Z56}K*3WYfWfjAB?|AT*n_)|_<>4;Z$`Y5Sk4OT^p66_8us*Y@Cg2a^jG0O;uR5!hHAyS6kJI;VI:h5")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B8
