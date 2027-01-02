import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 18 8 8 WidthRun18B9.result
def mask : Nat := (eval% MaskColumns.widthMask "d)L8CfI`zmpD>{`zli|%>nF`%Dh%(ao1uxNk$dU8fuwW=2Q{XcTI=4JKX$Y~LA1hU:GJ!W6n:^$OzZtU:O|~h^M3Z0q2>MG+6PhfD^bOXxaR2z;ED)T80&<d?~6H6IjYI=<CcZt2i|gKDb")
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
