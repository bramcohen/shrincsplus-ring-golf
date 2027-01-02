import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 18 8 7 WidthRun18B8.result
def mask : Nat := (eval% MaskColumns.widthMask "5T{pLGrns5<7!=~&MQLA`mm9Ef#pg#uI_@qM_a3+__Cx;OQ0rQ<}T0K)8{}$X1)fN$bBijMqmAcDfu7FblMNtlysHCp1;=@gw=NVir<6S_K)6^UVztXxOfKpMjU5fvr")
def result := mkRes 18 mask raw
theorem ok : Ok 18 mask raw := ok_of 18 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B7
