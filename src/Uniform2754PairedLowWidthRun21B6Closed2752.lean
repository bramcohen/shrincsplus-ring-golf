import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 6 WidthRun21B7.result
def mask : Nat := (eval% MaskColumns.widthMask "14=k9w19H(nAO+#3)9&r<8M8kaZCQ1XB:bS3kOpefoBIGt!xI^^7*QXMXg&0>7E^yq&}e5*$=|p$lwrOU~hV^AYIMtK!Jh|H|$<BpLRFcdTK`@Yh<nsdx_l:oJ?_k_26IX<OQbw{!MdbxTcelF38urj}=vWa4k|TCDn|hNxu;ftq^ER&f58m^dU(Y5fiBGig&JkUHl}@g1mYAT")
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B6
