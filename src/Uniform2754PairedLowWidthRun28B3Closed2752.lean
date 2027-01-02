import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 3 WidthRun28B4.result
def mask : Nat := (eval% MaskColumns.widthMask "42N+E=!*Qp@x5U<K;@cUgocDKtzdApKHMDhN_`On1)npkipq!{tyS&{y7{tE+q7|wfhn0T?G>Ht7^jl}Z0c{GR51Z`$tU<GW&b51g@>9Nt8HEk6h$qknD)@^9:8Vk8YxtC3OH!}xtEdn|`I2jrToo5U6s>:d9o)i{@Ug=")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (K mask raw 0 2) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B3
