import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 24 8 7 WidthRun24B8.result
def mask : Nat := (eval% MaskColumns.widthMask "3~OW+JaS>Db`XbpS$tJo;6=iPoPNC;s4g~em_)@ynT0op;glY92=MnB%r_1a)rO~P$8qrHZgwh&02xR$ql@E@_FP<&kQ{%XbJ$=:F${;lmIz<*A>l@?^mx+@Z:D;G:Mn$n2I&KkLzR<zR~2R9|FqmGJI8<Fv5ZOA#4<oIq)fyOI@")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
