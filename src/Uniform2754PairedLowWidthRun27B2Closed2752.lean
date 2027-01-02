import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 27 9 2 WidthRun27B3.result
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4B=nsdb@bv}W4l*jl^S=I7A*7z^y@D^XW?HN~9SO=I+I34ZN+uM_YpCFu?1a%?!iWNvyy4+&p}d^Mv%):BY)H#Wge4%=N^F_CcO%k")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
