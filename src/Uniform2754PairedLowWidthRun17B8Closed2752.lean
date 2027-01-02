import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowWidthRun17B9Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B9.data 17 8 8 WidthRun17B9.result
def mask : Nat := (eval% MaskColumns.widthMask "AMVh;^{|*79BKMV9xRt70$NqEa`>f$Lt2fN`ol0Wlh^n9GAWmkkE7%01Zvumt!3??Rh6w4xI|vrLqG|tRJjDN:ghK$N|hGMo(;x!wJrXn|)qjhAlQr`*;$g1~17E8^c~v}1)f5dybDuvux:21#4BN(tKiY!v<w&42$MuyWrbN<n3J#}z")
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B8
