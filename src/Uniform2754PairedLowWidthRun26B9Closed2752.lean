import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 26 9 9 WidthRun26B10.result
def mask : Nat := (eval% MaskColumns.widthMask "z*|kN!P;qCgXjKL0d8}wgT2c*rywv<uChx~U~WRY|&Hx6u=p~ux;rbNXdxirqdy)r4hq7Bi@6wT)9w+`f(s}XR^`*mj5)WZcEWXV{#o#R$SYsJ%<UCu)J`WUbMl:gae>tPpa=t)Ox&aL~JfnwAu?RTCC<4u34`r<`1guDABH7AE9jII^4")
def result := mkRes 26 mask raw
theorem ok : Ok 26 mask raw := ok_of 26 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B9
