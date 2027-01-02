import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 21 8 3 WidthRun21B4.result
def mask : Nat := (eval% MaskColumns.widthMask "C<waa^|t$+<G5eoSL_LQx21E%hQC5tL7*UZ#HY;@@twlO8F=Sg0Ed?frjWK<z~8s*G|ApML$S4qA;5OpfW*Js#H9h5OL*lfkJo#0Ht?{e`XfWMWhe_0|)?1cPqeISMSbuokDm^Js@6D7M>s1JI0t|q~0h+rmwKY6F>)1@z=V0i!Ml0tj@L$V;>p|7WG&GmqT9kUW5V+nUo#>vdrMn?SQF3")
def result := mkRes 21 mask raw
theorem ok : Ok 21 mask raw := ok_of 21 mask raw (hf := M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
