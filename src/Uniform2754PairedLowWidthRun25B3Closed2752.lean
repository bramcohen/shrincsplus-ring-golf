import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 3 WidthRun25B4.result
def mask : Nat := (eval% MaskColumns.widthMask "3hZ4}XH1>)d%;TtY{yl*T%vzrp6a<bO$%;Pho@kId>wjk0(CrBJ`8)sk|#:G(_sO?$lWx|d&YTuAZuCR0H^7Nq6My&2w6F_xe|B3rvJUX27&z:s!Pj>l3mNVvF^4Y9k+8q<EV~+uV*8WNQV1z{``9P`gtl0=9K&<bQ#Y;307&:H|*Sizhdm|mu")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B3
