import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 15 8 8 WidthRun15B9.result
def mask : Nat := (eval% MaskColumns.widthMask "1k{Qy*;gYH9aLiH@*myVQW<(=%ehUL~3yP7suylbN:D|tmv?&MK#1wAcYoYLHHRyzT4<8{+$j9KY3*B5mI_4+iPcBa6!a;`47Y<pvsD<cJB1i~XK!vpzYLCy~x)%C8Nx1(3c(t3Q@K!f(Z`K%Q2wezj7JTWG{t8TZf5w`DQ~")
def result := mkRes 15 mask raw
theorem ok : Ok 15 mask raw := ok_of 15 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B8
