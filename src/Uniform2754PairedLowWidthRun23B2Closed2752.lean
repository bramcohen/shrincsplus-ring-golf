import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 2 WidthRun23B3.result
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4Y3zPMdgi`md2R<<wX~=Rd~>=x}h`gD:~L@@xjb^H(wRxItz@5EAlY0v`Nkp?7%16G=h:MWMD2!rH8LkM?%kGeT)v9v_gs#k>tvj{")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B2
