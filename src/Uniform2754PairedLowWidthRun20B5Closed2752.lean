import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun20B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 20 8 5 WidthRun20B6.result
def mask : Nat := (eval% MaskColumns.widthMask "pR!ese5Cpt|9|H(+n+aKiPZ!{Fe^6<R>OL_L2l8eqXhXmKNOkpZ?^hqo~MkE~ikqi(fr|^F5b230nwhnt:P^7ARW#b={Ih|3x+V{~5XaN47D0KAtE@gH35ASd9?EUxM4Wm6rof*ITbfoV$hvIFJe8@UF+pj>w&cd=Eo")
def result := mkRes 20 mask raw
theorem ok : Ok 20 mask raw := ok_of 20 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 2)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B5
