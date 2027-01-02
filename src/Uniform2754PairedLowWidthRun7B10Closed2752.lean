import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 7 8 10 (memo (fastFinish 7))
def mask : Nat := (eval% MaskColumns.widthMask "5=9NVD;:uUyy|U~J<!hZ%>w<28lc}O3tUSx?kI`^8>Xz=Bttd@Q9y=x5$DRr`3Y$lPef(BG)~A&qJaHof4PyzhJq6zNeE)r;:H^=1:8m;XR?|gmPBk58I>:>HW<2:h0XS|GV~v")
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B10
