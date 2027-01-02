import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 24 8 10 (memo (fastFinish 24))
def mask : Nat := (eval% MaskColumns.widthMask "31v$MLg|p#h?aa`1W+5%5${pQPH$6(n@P%p#1avO%i`bL*mLkLgpth5q`{%us+<(>OFlSCQtJaM~w@t8:S+VX|l(uPLfqlC+)nF`NpG$1G^4NjaE_f5b?P!d6atcR!7VHiE%IJEtn|!Sp&rpxc^&p$=")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B10
