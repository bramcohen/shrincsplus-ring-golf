import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 23 8 10 (memo (fastFinish 23))
def mask : Nat := (eval% MaskColumns.widthMask "J{@nwtGu)(X}{y4sJzifi2vpHdH5y^Zt#<Ix5!nM940{cF7e2@k!V}A}{&rtW&V0W0B1f)=>e5rfq8r?z38e|!jOxzu}2AOJm|Zm4v2L}5OtwbNIt30C(mu6AA{~Q#LZme%gOQC3FGA0>M^t9z=jlI^Qd`JLejJ")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B10
