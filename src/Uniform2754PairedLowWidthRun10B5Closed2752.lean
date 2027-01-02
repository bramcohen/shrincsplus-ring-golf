import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 5 WidthRun10B6.result
def mask : Nat := (eval% MaskColumns.widthMask "1X*}?$Tp~*Nh^I~o+pSD=1in^=z__4zY*}>ml2DOeqjz_fI&LHIB%%AUF7Q8Ri7BQJ*qus!jrp(uuUHE0|$+>{`:9Qw*_OH{<xGwJxyEkuluuEXvOARAY{?db%IqE$m5:%aEi~qOkrYUdE@;(zu22AN`17V=vv$g%^l!~^}c$X>yICa1NEV4Thfo9@%A{<A%}0Gy5nw(tsf2;KEnUeg:o?g@YPCgh<w?|&!")
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B5
