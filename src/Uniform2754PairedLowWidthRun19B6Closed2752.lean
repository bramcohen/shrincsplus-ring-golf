import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 6 WidthRun19B7.result
def mask : Nat := (eval% MaskColumns.widthMask "2Le)fqkS)bF4&XiSGRHALRHB2o+HX8TqQ{kQ{!P?Xa6!E;jk7MqIy26@D4c179$&RmiB`qc;5BtplUD4:uFPIflc5_=Z3!}nfQGn14ujEz`VOg~{>Y_p9n$n}?LY2n;XYo193S2F`e=7klpOz(B{gVvxCVFBPXVFyX`a!!Xk;}+FCE`s^:VPVkOOLLW1kFRDh`4u")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
