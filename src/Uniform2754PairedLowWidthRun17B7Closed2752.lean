import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B8Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 7 WidthRun17B8.result
def mask : Nat := (eval% MaskColumns.widthMask "2$Q5rZs^w72~:INwS7K|f+RO~1BnB$LCRC:mxrH*#A;w{fzlaaN^EVx>=o`b?xsQv!_nM~$4+lA&7zkKUX2#p>HUpa4YM|V@6!J2bLI7ms#+#Tn{bTJTPRLsr#ebJcI}?2ID24opgQnt8Q=W")
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B7
