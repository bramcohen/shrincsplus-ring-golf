import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 6 WidthRun20B7.result
def mask : Nat := (eval% MaskColumns.widthMask "14=j~+^mM3Ub{+1a~YTlag(`+^no9R!;aaS+Rt@03cnYU%eXF^d^}hbXsWSBdTT?GI!LcM(%*J3A}cn>jfrg4mfV;|3VVuU9*~2&s0kb%#NVQ}K:A05^Z:!sZb;v$|T^6NplqLXHa?BLwHS1YhTuZt)Qs5wk3w+O;pZ^2rbq_|Lwp99_CqXe~x?^e{Cu0tE*$Jrfwi)Tjlky7D")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B6
